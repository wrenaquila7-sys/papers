#!/usr/bin/env python3
"""verify.py: runs the ancillary programs and compares their results with the stored outputs and with the numbers
printed in the paper.

Usage:  python3 verify.py          the checks of Section 3, the search program (two orders of the subsets), its
                                   controls, the row control with its mutant, the check of the list of sets, and the
                                   third program with the option -stab
        python3 verify.py --all    also the second program, the third program without the option -stab, and the runs
                                   of the third program behind Remark 6.8 (the long runs, see README)

Stored outputs of the third program are compared line by line: every RESULT line in its order, with all its fields
except the running time.

Each check prints PASS or FAIL. A program that ends with an unexpected exit status counts as a failed check, and so
does a stored output that is missing. The script exits with status 1 if any check fails. Compiled programs and the input of the second program go to a temporary
directory.
"""
import os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ALL = "--all" in sys.argv[1:]
results = []

def check(name, ok, detail=""):
    results.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name + ("   [" + detail + "]" if detail and not ok else ""), flush=True)

def run(cmd, cwd, stdin=None, expect=0):
    r = subprocess.run(cmd, cwd=cwd, stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    check("exit status %d of %s" % (expect, " ".join(os.path.basename(c) for c in cmd)), r.returncode == expect,
          "exit status %d" % r.returncode)
    return r.stdout

def stored(*path):
    name = os.path.join(HERE, *path)
    if not os.path.isfile(name):
        check("the stored file " + "/".join(path) + " exists", False, "missing")
        return ""
    return open(name).read()

def section(f, *args):
    # an unexpected error inside a group of checks is reported as a failed check, not as a traceback
    try:
        return f(*args)
    except Exception as e:
        check("the checks of %s() ran to the end" % f.__name__, False, repr(e)[:200])

def compile_cpp(src, exe, tmp, name=None):
    out = os.path.join(tmp, exe)
    r = subprocess.run(["g++", "-std=c++17", "-O3", src, "-o", out], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    check("compile " + (name or os.path.relpath(src, HERE)), r.returncode == 0, r.stderr[:200])
    return out

# numbers printed in the paper (Table 1)
KS = list(range(14, 24))
SUBSETS = [20058300, 17383860, 13037895, 8436285, 4686825, 2220075, 888030, 296010, 80730, 17550]
ORBITS = [127, 114, 91, 68, 47, 28, 16, 10, 5, 3]
CAPS = [33, 35, 37, 40, 42, 45, 47, 49, 52, 54]
FIRST = [22, 88, 279, 29, 118, 401, 919, 249, 561, 991]
AUDIT_SETS = [53, 73, 96, 98, 83, 50, 26, 15, 8, 6]
# Remark 6.8: targets at which the search answers no, and targets at which it answers yes (baselines of Table 1)
TARGETS_NO = [(15, 35), (16, 36), (17, 38), (18, 39), (19, 45), (20, 45), (21, 48)]
TARGETS_YES = [(14, 33), (15, 34), (16, 35), (17, 37), (18, 38), (19, 44), (20, 44), (22, 52), (23, 54)]
# Remark 6.8: a set O with 21 elements (as a bit set) for which the search answers yes at the target 47
MASK47 = 20774911
# Remark 6.8: the largest values of N_4 known for N_3 = 14, ..., 23 (sets set14, ..., set23 of controls/sets.tsv)
KNOWN = [23, 26, 28, 30, 36, 37, 38, 40, 44, 49]

def band_lines(text):
    rows = {}
    for line in text.splitlines():
        m = re.match(r"k (\d+) masks (\d+) orbits (\d+) cap (\d+) prefixes (.*)$", line)
        if m:
            rows[int(m.group(1))] = (int(m.group(2)), int(m.group(3)), int(m.group(4)), [int(x) for x in m.group(5).split()])
    return rows

def checks_section3():
    d = os.path.join(HERE, "checks")
    out = run([sys.executable, "checks.py"], d)
    check("checks.py reproduces checks/checks.log", out == stored("checks", "checks.log"))
    check("Lemma 3.2: table of (size, lines, number of functions)",
          "[((5, 1, 81), 72), ((5, 2, 27), 54), ((6, 2, 81), 12), ((6, 3, 27), 72), ((7, 5, 27), 36), ((8, 8, 27), 9), ((9, 12, 27), 1)]" in out)
    check("Lemma 3.5(a): suitable m for every class of b (2 for 18 and 4 for 9, 6 for 18 and 4 for 9)",
          "model 5 kernel test Counter({2: 18, 4: 9})" in out and "model 6 kernel test Counter({6: 18, 4: 9})" in out)
    check("Lemma 3.5(c): the two sets of seven pairs",
          "model 6 outside 1 [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1)]" in out and
          "model 6 outside -1 [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]" in out)
    check("Remark 3.7: the two sets have (points, k, N_4) = (21, 15, 21) and (37, 23, 33)",
          "actual model 5 A,k,N4 21 15 21" in out and "actual model 6 A,k,N4 37 23 33" in out)
    out = run([sys.executable, "shapes.py"], d)
    check("shapes.py reproduces checks/shapes.log", out == stored("checks", "shapes.log"))
    check("shapes.py: the same table, by (size, lines, dimension)",
          "[((5, 1, 4), 72), ((5, 2, 3), 54), ((6, 2, 4), 12), ((6, 3, 3), 72), ((7, 5, 3), 36), ((8, 8, 3), 9), ((9, 12, 3), 1)]" in out)
    check("shapes.py: all 27 classes of b served, and the two sets of Remark 3.7",
          out.count("all lifts hit 27") == 2 and "ambient model 21 15" in out and "ambient model 37 23" in out)

def search_program(tmp):
    d = os.path.join(HERE, "search")
    exe = compile_cpp(os.path.join(d, "band.cpp"), "band", tmp)
    out = run([exe, "14", "23"], d)
    check("band 14 23 reproduces search/band.log", out == stored("search", "band.log"))
    rows = band_lines(out)
    check("Theorem 6.6: no surviving prefix for k = 14, ..., 23 (ten result lines)", sorted(rows) == KS and "surviving" not in out)
    check("Table 1: numbers of k-subsets, orbits, floor(64k/27)",
          [rows.get(k, (0, 0, 0, []))[:3] for k in KS] == list(zip(SUBSETS, ORBITS, CAPS)))
    check("Table 1: numbers of first rows", [rows.get(k, (0, 0, 0, [0]))[3][0] for k in KS] == FIRST)
    out2 = run([exe, "14", "23", "13"], d)
    check("band 14 23 13 reproduces search/band_order13.log", out2 == stored("search", "band_order13.log"))
    rows2 = band_lines(out2)
    check("other order of the subsets: no surviving prefix, same orbits and first rows",
          sorted(rows2) == KS and "surviving" not in out2 and
          all(rows2[k][:3] == rows[k][:3] and rows2[k][3][0] == rows[k][3][0] for k in KS if k in rows and k in rows2))
    out3 = run([exe, "control", "36"], d)
    check("control: the set with (N_3, N_4) = (18, 36) survives at the target 36", "target 36 survives 1" in out3)
    out4 = run([exe, "control", "43"], d, expect=1)
    check("control: the same set O does not survive at the target 43", "target 43 survives 0" in out4)
    check("controls reproduce search/control.log", out3 + out4 == stored("search", "control.log"))
    return exe

def row_control(tmp):
    d = os.path.join(HERE, "controls")
    exe = compile_cpp(os.path.join(d, "rowcheck.cpp"), "rowcheck", tmp)
    out = run([exe, "sets.tsv"], d)
    check("rowcheck reproduces controls/rowcheck.log", out == stored("controls", "rowcheck.log"))
    check("rowcheck: no row and no placement rejected, all states valid",
          " rejected 0\n" in out and "not valid 0" in out and "ROW REJECTED" not in out and "PLACEMENT REJECTED" not in out)
    check("rowcheck: the first set of Remark 3.7 has a row with five positions and labels in a plane",
          "model5 points 21 N3 15 N4 21 rows with labels in a plane (six forms) 6" in out)
    # mutant: a plane test that rejects every row whose bound lies in a plane must reject that row
    src = stored("search", "band.cpp")
    old = "    if(!planar(allowed)) return true;\n"
    check("mutant: the line to change occurs once in band.cpp", src.count(old) == 1)
    md = os.path.join(tmp, "mutant"); os.makedirs(os.path.join(md, "search")); os.makedirs(os.path.join(md, "controls"))
    open(os.path.join(md, "search", "band.cpp"), "w").write(src.replace(old, old + "    return false;\n"))
    open(os.path.join(md, "controls", "rowcheck.cpp"), "w").write(stored("controls", "rowcheck.cpp"))
    mexe = compile_cpp(os.path.join(md, "controls", "rowcheck.cpp"), "rowcheck_mutant", tmp,
                       name="controls/rowcheck.cpp with the changed copy of search/band.cpp")
    r = subprocess.run([mexe, os.path.join(d, "sets.tsv")], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    check("mutant control: the changed plane test rejects the planar row of model5 (the control can fail)",
          r.returncode == 1 and r.stdout.count("ROW REJECTED model5") == 6)
    # second list of sets: positions with more than one label, and a row with five positions and six labels in a plane
    out = run([exe, "more_controls.tsv"], d)
    check("rowcheck reproduces controls/rowcheck_more.log", out == stored("controls", "rowcheck_more.log"))
    check("rowcheck, second list: no row and no placement rejected, all states valid",
          " rejected 0\n" in out and "not valid 0" in out and "ROW REJECTED" not in out and "PLACEMENT REJECTED" not in out)
    check("rowcheck, second list: the set extra5 has (N_3, N_4) = (21, 31) and a row with labels in a plane",
          "extra5 points 32 N3 21 N4 31 rows with labels in a plane (six forms) 6" in out)
    # second mutant: an equality step (P3) that is applied without its hypothesis must be detected on the second list
    old2 = "                if(sizeOf(all)==a->h) {"
    check("second mutant: the line to change occurs once in band.cpp", src.count(old2) == 1)
    md2 = os.path.join(tmp, "mutant2"); os.makedirs(os.path.join(md2, "search")); os.makedirs(os.path.join(md2, "controls"))
    open(os.path.join(md2, "search", "band.cpp"), "w").write(src.replace(old2, "                if(sizeOf(all)>=a->h) {"))
    open(os.path.join(md2, "controls", "rowcheck.cpp"), "w").write(stored("controls", "rowcheck.cpp"))
    mexe2 = compile_cpp(os.path.join(md2, "controls", "rowcheck.cpp"), "rowcheck_mutant2", tmp,
                        name="controls/rowcheck.cpp with the second changed copy of search/band.cpp")
    r = subprocess.run([mexe2, os.path.join(d, "more_controls.tsv")], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    check("second mutant control: the changed equality step is detected on the set extra5 (the control can fail)",
          r.returncode == 1 and ("PLACEMENT REJECTED extra5" in r.stdout or "STATE NOT VALID extra5" in r.stdout))
    r = subprocess.run([mexe2, os.path.join(d, "sets.tsv")], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    check("second mutant control: the first list alone does not detect the changed equality step",
          r.returncode == 0 and r.stdout == stored("controls", "rowcheck.log"))
    bexe2 = compile_cpp(os.path.join(md2, "search", "band.cpp"), "band_mutant2", tmp,
                        name="the second changed copy of search/band.cpp")
    r = subprocess.run([bexe2, "23", "23"], cwd=d, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    check("second mutant control: the changed program finds 990 first rows for k = 23, where Table 1 has 991",
          r.returncode == 0 and band_lines(r.stdout).get(23, (0, 0, 0, [0]))[3][0] == 990)

def set_control():
    d = os.path.join(HERE, "controls")
    out = run([sys.executable, "-B", "setcheck.py", "sets.tsv", "--selftest"], d)
    check("setcheck reproduces controls/setcheck.log", out == stored("controls", "setcheck.log"))
    lines = out.splitlines()
    check("setcheck: its self-test fails on a set with a point removed", lines and lines[0].endswith("lattice-convex False"))
    check("setcheck: all 13 sets are lattice-convex", sum(l.endswith(" lattice-convex") for l in lines) == 13 and "NOT" not in out)
    got = {}
    for l in lines[1:]:
        w = l.split()
        got[w[0]] = (int(w[4]), int(w[6]))
    check("Remark 6.8: the sets set14, ..., set23 have N_3 = 14, ..., 23 and N_4 = 23, 26, 28, 30, 36, 37, 38, 40, 44, 49",
          [got.get("set%d" % k) for k in KS] == list(zip(KS, KNOWN)))
    check("the sets model5, model6, prism have (N_3, N_4) = (15, 21), (23, 33), (18, 36)",
          [got.get(n) for n in ("model5", "model6", "prism")] == [(15, 21), (23, 33), (18, 36)])
    out = run([sys.executable, "-B", "setcheck.py", "more_controls.tsv"], d)
    check("setcheck reproduces controls/setcheck_more.log", out == stored("controls", "setcheck_more.log"))
    check("setcheck, second list: longprism and extra5 are lattice-convex with (N_3, N_4) = (18, 36) and (21, 31)",
          out.splitlines() == ["longprism points 45 N3 18 N4 36 lattice-convex", "extra5 points 32 N3 21 N4 31 lattice-convex"])

def result_rows(text):
    # Preserve order, multiplicity and all fields except the clock.
    return [re.sub(r"\s+cpu=\S+\s*$", "", line)
            for line in text.splitlines() if line.startswith("RESULT ")]

def mask_rows(text):
    # the line of the run for one set O without its clock, and the line with the surviving node
    return [re.sub(r"\s+cpu=.*$", "", line) for line in text.splitlines() if line.startswith("MASK ") or line.startswith("  survivor ")]

def target_lines(text):
    return [(int(m.group(1)), int(m.group(2)), m.group(3)) for m in
            re.finditer(r"^RESULT k=(\d+) b=\d+ t=(\d+) : (\w+)", text, re.M)]

def remark_runs(exe):
    d = os.path.join(HERE, "third")
    emitted = []
    for k, t in TARGETS_NO:
        emitted.append(run([exe, "-k", str(k), str(k), "-stab", "-t", str(t)], d))
    for k, t in TARGETS_YES:
        emitted.append(run([exe, "-k", str(k), str(k), "-stab", "-t", str(t), "-first"], d))
    transcript = "\n".join(emitted)
    got = target_lines(transcript)
    want = [(k, t, "EXHAUSTS") for k, t in TARGETS_NO] + [(k, t, "SURVIVORS") for k, t in TARGETS_YES]
    check("Remark 6.8: no surviving node at the targets 35, 36, 38, 39, 45, 45, 48 for k = 15, ..., 21", got[:7] == want[:7])
    check("Remark 6.8: a surviving node at the targets 33, 34, 35, 37, 38, 44, 44, 52, 54 for k = 14, ..., 20, 22, 23", got[7:] == want[7:])
    check("Remark 6.8: same result lines as third/search3_targets.log", result_rows(transcript) == result_rows(stored("third", "search3_targets.log")))
    out = run([exe, "-mask", str(MASK47), "-t", "47", "-stab", "-first"], d)
    check("Remark 6.8: a surviving node at k = 21 and the target 47 for the set O with the number %d" % MASK47,
          ("MASK %d k=21 b=5 t=47 need=7 " % MASK47) in out and " : ACCEPTS surv=1 " in out and "\n  survivor [p0 " in out)
    check("Remark 6.8: same lines as third/search3_mask47.log (times apart)",
          mask_rows(out) == mask_rows(stored("third", "search3_mask47.log")) and len(mask_rows(out)) == 2)

def third_lines(text):
    rows = {}
    for line in text.splitlines():
        m = re.match(r"RESULT k=(\d+) b=(\d+) t=(\d+) : (\w+) \(masks with survivors: (\d+) of (\d+)\) options=\d+ counts (\d+)", line)
        if m:
            rows[int(m.group(1))] = (m.group(4), int(m.group(5)), int(m.group(6)), int(m.group(7)))
    return rows

def third_program(tmp):
    d = os.path.join(HERE, "third")
    exe = compile_cpp(os.path.join(d, "search3.cpp"), "search3", tmp)
    out = run([exe, "-k", "14", "23", "-stab"], d)
    rows = third_lines(out)
    check("third program: targets, baselines and row order",
          [re.match(r"RESULT k=(\d+) b=(\d+) t=(\d+) ", line).groups() for line in result_rows(out)]
          == [(str(k), str(b), str(t+1)) for k,b,t in zip(KS,[4,4,4,4,4,5,5,5,6,6],CAPS)])
    check("third program with -stab: EXHAUSTS for k = 14, ..., 23", sorted(rows) == KS and all(rows[k][0] == "EXHAUSTS" for k in rows))
    check("third program: the numbers of orbits of Table 1", [rows.get(k, (0, 0, 0, 0))[2] for k in KS] == ORBITS)
    check("third program with -stab: the numbers of first rows of Table 1", [rows.get(k, (0, 0, 0, 0))[3] for k in KS] == FIRST)
    check("third program with -stab: same result lines as third/search3_first_rows.log (times apart)",
          result_rows(out) == result_rows(stored("third", "search3_first_rows.log")))
    if ALL:
        out = run([exe, "-k", "14", "23"], d)
        rows = third_lines(out)
        check("third program without -stab: EXHAUSTS for k = 14, ..., 23",
              sorted(rows) == KS and all(rows[k][0] == "EXHAUSTS" for k in rows))
        check("third program without -stab: same result lines as third/search3.log (times apart)",
              result_rows(out) == result_rows(stored("third", "search3.log")))
        remark_runs(exe)

def second_program(tmp):
    d = os.path.join(HERE, "audit")
    dat = os.path.join(tmp, "audit.dat")
    with open(dat, "w") as f:
        r = subprocess.run([sys.executable, "-B", os.path.join(d, "audit_inputs.py")], cwd=tmp, stdout=f,
                           stderr=subprocess.PIPE, text=True)
    check("audit_inputs.py runs", r.returncode == 0, r.stderr[:200])
    made = os.path.join(tmp, "audit_inputs.log")
    check("audit_inputs.py reproduces audit/audit_inputs.log",
          os.path.isfile(made) and open(made).read() == stored("audit", "audit_inputs.log"))
    exe = compile_cpp(os.path.join(d, "audit.cpp"), "audit", tmp)
    with open(dat) as f:
        out = run([exe], d, stdin=f)
    check("audit reproduces audit/audit.log", out == stored("audit", "audit.log"))
    check("second program: its control survives and no prefix survives",
          "lowered-cap control survived" in out and "prefix survived" not in out)
    counts = [int(m.group(2)) for m in re.finditer(r"^k (\d+) checked (\d+)$", out, re.M)]
    check("second program: numbers of sets examined for k = 14, ..., 23", counts == AUDIT_SETS)

if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        section(checks_section3)
        section(search_program, tmp)
        section(row_control, tmp)
        section(set_control)
        section(third_program, tmp)
        if ALL:
            section(second_program, tmp)
    print("ALL CHECKS PASSED" if all(results) else "SOME CHECKS FAILED", "(%d checks)" % len(results))
    sys.exit(0 if all(results) else 1)
