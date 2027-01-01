#!/usr/bin/env python3
"""Replay the certificate of the bound 1.45510009. See README.md."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
import gzip
import os
import re
import struct
import subprocess
import tempfile
import time

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE")
os.chdir(Path(__file__).resolve().parent)
DATA = Path("data")
SHAPE = DATA / "shape.bin.gz"
FLAGS = ["g++", "-std=c++20", "-O3", "-march=native", "-UNDEBUG",
         "-fno-fast-math", "-ffp-contract=off", "-fsanitize=undefined,float-cast-overflow",
         "-fsanitize-undefined-trap-on-error"]


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def inputs(tmp):
    for row in Path("SHA256SUMS").read_text().splitlines():
        wanted, filename = row.split()
        assert digest(Path(filename)) == wanted, filename
    assert list(map(int, (DATA / "charge.threshold").read_text().split())) == (
        [0]*7 + [36]*17 + [0]*13)
    # Reconstruct the majorant by ADDING three positive increments.
    rows = (DATA / "charge.tab").read_text().splitlines()
    assert len(rows) == 29 + 37*22
    for j, row, angle, increment in [(8, 5, 59, 150), (12, 14, 75, 7320),
                                      (31, 13, 75, 223360)]:
        i = 30 + 22*j + row
        k = rows[1].split().index(str(angle))
        values = rows[i].split()
        values[k] = str(int(values[k]) + increment)
        rows[i] = " ".join(values)
    (tmp / "charge.tab").write_bytes(("\n".join(rows) + "\n").encode())
    assert digest(tmp / "charge.tab") == "276d6cf374459dd4f2e064fdb87557ac467c0d5231626ecc0b69f5d60392bd32"
    for tail in ["charge.threshold", "charge.extra"]:
        (tmp / tail).write_bytes((DATA / tail).read_bytes())
    sizes = []
    with gzip.open(SHAPE, "rb") as f:
        f.read(10)
        for i in range(31):
            bits, = struct.unpack("<I", f.read(4))
            assert bits % 2 and 0 < bits < 50000000
            length = (bits + 7)//8
            assert len(f.read(length)) == length
            sizes.append((bits + 1)//2)
        assert not f.read()
    assert sum(sizes) == 29762516
    print("Inputs pass, 31 roots,", sum(sizes), "hint leaves", flush=True)
    return sizes


def constants():
    # Integer square roots, Machin's identity and alternating Taylor bounds.
    def root(x, upper=0):
        n = 10**40
        return F(isqrt(int(x*n*n)) + upper, n)

    def atan(x, terms):
        return sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(terms))

    pi_l = 16*atan(F(1, 5), 32) - 4*atan(F(1, 239), 33)
    pi_u = 16*atan(F(1, 5), 33) - 4*atan(F(1, 239), 32)
    r = F(3, 8)
    lo = 5*root(5)*pi_l/24 - 2*r*root(r, 1)*F(".018296")
    hi = 5*root(5, 1)*pi_u/24 - 2*r*root(r)*F(".018296")
    assert F("1.45510009440420030610") < lo < hi < F("1.45510009440420030611")
    assert 5*root(5, 1)*pi_u*root(F(8, 3), 1)*4/(24*3) < F("3.2")
    assert F(".736")*64/3 - F("3.2") > 12

    def sigma(s, upper=0):
        return (1-2*root(s, 1-upper)/3-root((1-2*s/3)/3, 1-upper))/2

    c = F(".49")
    assert F(".32")*sigma(c) > F(".0095324") > 3*F(".003")
    assert (1-root(3, 1)/2)/4 > sigma(c, 1)
    assert sigma(F(0), 1) < F(".3") and sigma(r, 1) < F(".05")
    assert F(".33")*sigma(F(1, 1024)) > F(".066")
    assert F(".5")*pi_u/(2*root(F(".75"))*(c-F(42, 128))) < F("5.7")
    assert F(40, 32)/(2+18/root(25*33, 1)) < F(".479")
    # cos(1.24) < 1/3, atan(2 sqrt(5/6)/7) > .25
    x = F("1.24")
    assert 1-x**2/2+x**4/24 < F(1, 3)
    assert atan(2*root(F(5, 6))/7, 4) > F(".25")
    assert F(".132")*x/F(".25") < F(".700")
    print("1.45510009440420030610 < density bound < 1.45510009440420030611")


def schedule():
    # Each tuple is (root, mode, piece, number of pieces).
    counts = [3,1,1,2,14,3,2,3,5,8,22,27,7,5,4,2,1,1,1,1,4,12,1,1,1,1,1,1,1,1,3]
    assert len(counts) == 31
    for i, n in enumerate(counts):
        for p in range(n):
            yield i, 0, p, n
    for mode, n in [(1, 7), (2, 25)]:
        for p in range(n):
            yield 30, mode, p, n


def name(t):
    i, m, p, n = t
    return f"b{i:02}-{i:02}-{p:02}-{m}"


def engine(t):
    i, m, p, n = t
    k = 3 if i < 17 else 2 if i in (20, 21) else 1
    option = ""
    if i == 4 and p >= 3:
        option = "II_CORRECTION"
    if (i, m, p) == (30, 0, 0):
        option = "EXTENDED_RECEIPT"
    return k, option


def expected():
    records = {}
    for line in Path("expected.txt").read_text().splitlines():
        if line.startswith("["):
            assert line.endswith("]") and line[1:-1] not in records
            records[line[1:-1]] = group = []
        else:
            group.append(line)
    assert set(records) == {name(t) for t in schedule()} | {"retry", "pair", "partial", "ring"}
    return records


def audit(records, sizes):
    # These tests also apply to computed jobs by equality of their full
    # records with the expected ones, up to CPU time.
    pending = []
    total_calls = checked = 0
    for t in schedule():
        i, m, p, n = t
        k, _ = engine(t)
        kind = 0 if i < 17 else 1 if i < 26 else 2 if i == 26 else 3
        block = records[name(t)]
        assert block[1] == (f"RUN mode {m} kind {kind} error 18296 engine {k} "
                            f"route {i} {i} portion {p} {n} depth 0 stride 1 budget 35000")
        d = block[-1].split()
        assert d[:2] == ["DONE", f"{i:02}"]
        assert d[2::2] == "total selected pruned checked calls failed height".split()
        L, selected, pruned, count, calls, failed, depth = map(int, d[3::2])
        assert L == sizes[i] and depth <= 113
        assert selected == (p+1)*L//n - p*L//n == pruned + count
        assert 0 <= pruned <= selected and (i == 30 or pruned == 0)
        checked += count
        total_calls += calls
        assert block[-2].startswith(f"PACK {i:02} ")
        opens = [z for z in block if z.startswith("OPEN ")]
        assert len(opens) == failed
        for line in opens:
            assert kind == m == 0 and k == 3
            tag, root, dep, idx, *ends = line.split()
            assert tag == "OPEN" and int(root) == i and len(ends) == 12
            assert 0 <= int(dep) <= 113 and p*L//n < int(idx) <= (p+1)*L//n
            pending.append(line[5:])
    assert checked == 36700787 and total_calls == 54586332
    assert len(pending) == len(set(pending)) == 34
    retry = records["retry"]
    assert retry[1] == "AGAIN mode 0 kind 0 error 18296 engine 3 budget 2000000"
    assert retry[2:-1] == ["CLOSED " + line for line in sorted(pending)]
    assert retry[-1] == "END boxes 34 calls 1284498 failed 0 height 69"
    print("Record audit: 172 blocks, 54586332 calls, 34 deferred, 1284498 retry calls")
    return "".join("OPEN " + line + "\n" for line in sorted(pending))


def run(tmp, mode, threads):
    sizes = inputs(tmp)
    constants()
    records = expected()
    deferred = audit(records, sizes)

    def build(src, binary, *flags):
        print("Compiling", binary, flush=True)
        subprocess.run(FLAGS + [src + ".cpp", "-o", tmp / binary, *flags], check=True)

    def replay(key, exe, *args, stdin=""):
        raw = subprocess.check_output([tmp / exe, *map(str, args)], text=True, input=stdin)
        output = re.sub(r" CPU [0-9.]+$", "", raw, flags=re.M).splitlines()
        if output != records[key]:
            raise RuntimeError(f"{key} output differs from expected.txt\n{raw}")
        return output[-1]

    build("ring", "ring")
    print(replay("ring", "ring", *[DATA / ("charge." + x) for x in ("tab","threshold","extra")]))
    for which in ("pair", "partial"):
        build(which, which, "-DBITS=40")
        print(replay(which, which))
    if mode == "quick":
        print("QUICK PASS (priced local calls checked by record only)")
        return
    tasks = list(schedule())
    assert len(tasks) == len(set(tasks)) == 172
    if mode == "sample":
        keys = {(0,0,2), (4,0,3), (17,0,0), (20,0,0), (26,0,0),
                (27,0,0), (30,0,0), (30,1,0), (30,2,0)}
        tasks = [t for t in tasks if t[:3] in keys]
        assert len(tasks) == len(keys)
    # Compilations are serial. Only the independent calls below run in parallel.
    def local(k, opt):
        return f"check{k}{opt}"

    for k, opt in sorted({engine(t) for t in tasks} | {(3,"RETRY")}):
        build("local", local(k,opt), "-DDOMAIN38=490479", "-DP03_FAST=1",
              f"-DP03_ENGINE={k}", *(["-D"+opt] if opt else []), "-lz")

    def check(t):
        i, m, p, n = t
        replay(name(t), local(*engine(t)), m, 18296, tmp / "charge.tab", SHAPE,
               i, i, p, n, 0, 1, 35000, 200000)
        print(name(t), "pass", flush=True)

    # Put the more expensive jobs first. Verify every result before retry.
    tasks.sort(key=lambda t: -int(records[name(t)][-1].split()[11]))
    with ThreadPoolExecutor(max_workers=threads) as pool:
        list(pool.map(check, tasks))
    print(replay("retry", local(3,"RETRY"), 0, 18296, DATA/"charge.tab", 0, 2000000,
                 stdin=deferred))
    if mode == "full":
        print("FULL PASS (55870830 priced local calls, zero unresolved boxes)")
    else:
        print("SAMPLE PASS (9 of 172 blocks recomputed, all 34 retries recomputed)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["quick","sample","full"])
    parser.add_argument("--jobs", type=int, choices=range(1,5), default=1)
    args = parser.parse_args()
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="replay-", dir=Path.cwd()) as tmp:
        run(Path(tmp), args.mode, args.jobs)
    print("Elapsed %.1f seconds" % (time.monotonic() - start))
