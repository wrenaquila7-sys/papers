"""Rebuild the tables, run the enumerations and test the equality thresholds."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Enable assertions")
HERE = Path(__file__).resolve().parent
PYTHON = [sys.executable, "-B"]
CXX = [os.environ.get("CXX", "g++"), "-std=c++20", "-O3"]


def say(*a, **kwargs):
    print(*a, flush=True, **kwargs)


def run(*args, save=None, status=0):
    with open(save or os.devnull, "w") as f:
        p = sp.run(args, text=True, stdout=f if save else sp.PIPE, stderr=sp.PIPE)
    if p.returncode != status:
        raise RuntimeError(f"{args} returned {p.returncode}\n{p.stderr}\n{(p.stdout or '')[-1000:]}")
    return (p.stderr if save else p.stdout).splitlines()


def compile_program(src, name, *flags):
    run(*CXX, *flags, HERE / (src + ".cpp"), "-o", name)


def rows(name):
    with open(name, "rb") as f:
        return sum(1 for _ in f)


def record(log, prefix):
    return next(s for s in reversed(log) if s.startswith(prefix))


def old():
    log = run(*PYTHON, HERE / "three.py")
    assert sum("PASS" in s for s in log) >= 4
    say("Three-site arithmetic PASS")
    log = run(*PYTHON, HERE / "four/verify.py")
    assert log == (HERE / "four/verification.txt").read_text().splitlines()
    tight = [s for s in log if s.startswith("tight ")]
    assert len(tight) == 3 and all(" T 24 " in s for s in tight)
    say("Four-site verification and controls PASS")
    for s in tight:
        say(s)


def crosscheck(*modes):
    for mode in modes:
        log = run("./sizes", str(mode))
        assert log[-1] == "PASS full size sets"
        say(*log, sep="\n")


def five():
    for name in ("arithmetic", "win", "witness"):
        log = run(*PYTHON, HERE / (name + ".py"))
        assert log[-1] == ("canonical 66" if name == "win" else "PASS")
        for s in log:
            say(s)
    assert rows("w.txt") == 66
    compile_program("rainbow/counts", "count5")
    run("./count5", save="counts.dat")
    assert rows("counts.dat") == 47241
    say("Five colours, 47241 size patterns")
    if args.sizes:
        crosscheck(5)
    compile_program("rainbow/testmain", "test5")
    say("Block | patterns, joined, after deletion, complete, tight, reweighted")
    for name, tag, expected in [
        ("Simplex", 4, [244, 576070, 35618, 6630, 1, 26]),
        ("Pyramid", 5, [3000, 706896, 38389, 47496, 0, 0]),
        ("Prism", 6, [699, 41, 6, 0, 0, 0]),
        ("Octahedron", 8, [1125, 263440, 59408, 88902, 0, 0])]:
        log = run("./test5", str(tag))
        a = record(log, "search ").split()[1:]
        data = [int(record(log, "patterns ").split()[1])] + [int(a[i]) for i in (5, 13, 20, 21, 22)]
        assert data == expected, data
        assert [s for s in log if s.startswith("TIGHT ")] == (["TIGHT 4334343443 t=30"] if tag == 4 else [])
        say(name, *data)
    Path("mix").mkdir()
    copyfile(HERE / "mix/maps.dat", "mix/maps.dat")
    for src in ("project", "list"):
        compile_program("mix/" + src, src)
    log = run("./project", "0", "66", save="graphs.dat")
    assert log[-1] == "TOTAL 8963" and rows("graphs.dat") == 8963
    say("Projection PASS, 8963 graphs")
    log = run("./list", "graphs.dat")
    assert log[-1] == "PASS 8963 graphs, 1427273 final comparisons, 1 tight."
    a = record(log, "progress ").split()[1:]
    data = [int(a[i]) for i in (6, 8, 9, 10, 15, 16, 17, 19, 20)]
    assert data == [565534, 113576989, 96957166, 22995391, 1759140, 1427273, 1, 12, 1], data
    assert record(log, "EQUAL ").startswith("EQUAL 0 250120350259 77716357650 77716357650 77716357650 30 10 ")
    say("Links, double subsets, tetrahedron counts, clique caps, lists, tests, tight, height, other")
    say(*data)
    say(log[-1])
    compile_program("rainbow/testmain", "neg1", "-DNEG")
    log = run("./neg1", "4", status=3)
    assert record(log, "FAIL ") == "FAIL 4334343443 t=30"
    say("Expected failure at 4334343443, T = 30")
    compile_program("mix/list", "neg2", "-DNEG")
    Path("one.dat").write_text("0 250120350259\n")
    log = run("./neg2", "one.dat", status=3)
    assert record(log, "FAIL ").startswith("FAIL 0 250120350259 77716357650 77716357650 77716357650 30 10 ")
    say("Expected failure at graph 250120350259, T = 30")


def six():
    log = run(*PYTHON, HERE / "fivefaces.py")
    assert log[-1] == "PASS"
    for s in log[:-1]:
        say(s.split(" approx")[0])
    say("Local face tests PASS")
    say("Case | patterns, graphs, after deletion, complete, rank failures, strict, tight")
    totals = [0] * 7

    def report(case, result):
        p, g, c, n, r, s, t = result
        assert n == r+s+t and 0 <= c <= g and p >= 0
        say(case, *result)
        totals[:] = [a+b for a, b in zip(totals, result)]

    def process(case, program, filename, count, small=False, tight=0):
        assert rows(filename) == count
        if not count:
            report(case, [0]*7)
            return
        cmd = ["./" + program]
        if program != "one":
            cmd.append(filename)
        log = run(*cmd)
        msg = "PASS flat parity"
        if program in ("lowtest", "plan"):
            msg = "PASS anchored parity" + (", tight 3" if tight else "")
        assert log[-1] == msg
        if small:
            a = record(log, "case ").split()
            assert list(map(int, a[-3:-1])) == [0, 0]
            values = [int(a[1])] + list(map(int, a[3:9]))
        else:
            values = list(map(int, record(log, "done ").split()[1:-1]))
        p, g, c, n, missing, r, tested = values
        assert p == count and missing == 0
        report(case, [p, g, c, n, r, tested-tight, tight])

    compile_program("dense/final", "none")
    for t in ("38", "39"):
        log = run("./none", t)
        a = record(log, "total ").split()
        g, c, n = (int(a[i]) for i in (1, 3, 7))
        report("None-" + t, [1, g, c, n, 0, n, 0])
    run(*PYTHON, HERE / "many/order.py", save="cases.dat")
    compile_program("many/flat", "one")
    process("One", "one", "cases.dat", 23, small=True)
    counts = [105, 925, 4605, 14224, 30808, 47282, 52382, 41647, 23240,
              8733, 2068, 170, 1, 2, 0, 0, 0]
    for src in ("full", "test", "limited", "strict"):
        compile_program("plane/" + src, src)
    for t, count in enumerate(counts, 38):
        f = "c" + str(t)
        run("./full" if t <= 40 else "./limited", str(t), save=f)
        process("Several-" + str(t), "test" if t <= 40 else "strict", f, count, small=t <= 40)
    assert totals[0] == 226217
    for src in ("low", "lowtest", "order", "plan"):
        compile_program("paired/" + src, src)
    run("./low", save="low.dat")
    process("Paired-36-39", "lowtest", "low.dat", 16439, tight=3)
    run("./order", save="high.dat")
    process("Paired-40-54", "plan", "high.dat", 2769008)
    assert totals[3:] == [103727, 36715, 67009, 3], totals
    say("Six-site totals", *totals)
    if args.sizes:
        crosscheck(6, 7)
    compile_program("paired/lowtest", "neg3", "-DNEG")
    log = run("./neg3", "low.dat", status=3)
    assert log[-1] == "FAIL T=36"
    say("Expected failure at a paired list, T = 36")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", choices=("old", "five", "six", "all"), default="all", nargs="?")
    parser.add_argument("--sizes", action="store_true", help="also enumerate size vectors in a second order")
    args = parser.parse_args()
    start = Path.cwd()
    with TemporaryDirectory(prefix="replay-", dir=start) as work:
        try:
            os.chdir(work)
            os.environ["TMPDIR"] = str(work)
            if args.sizes:
                compile_program("sizes", "sizes")
            for task in (old, five, six):
                if args.part in ("all", task.__name__):
                    task()
        finally:
            os.chdir(start)
    say("Verification PASS", args.part)
