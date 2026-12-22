#!/usr/bin/env python3
"""verify.py: runs the ancillary programs and checks the numerical results that the paper takes from them.

The two computer-assisted steps of the paper are the planar classification modulo 4 (Proposition 5.3) and the section check
(Proposition 5.11). The other programs that it runs confirm statements that the paper proves by hand: the census
(Lemma 6.12), the family check (Proposition 9.2) and the planar classification modulo 5 (it confirms Proposition 10.7 and
gives the table of Remark 10.8).

Usage:  python3 verify.py          fast checks (planar classifications modulo 4 and modulo 5 twice each, section check twice,
                                   census, family check fam2.py)
        python3 verify.py --all    also the exhaustive family checker fam.c

Each check prints PASS or FAIL. A program that ends with a nonzero exit status counts as a failed check. The script exits
with status 1 if any check fails. It does not run family/slack.py (Remark 9.3) or the planar5 programs with the arguments
5 16 (Appendix A.2, last paragraph) and 4 16 (README).
"""
import os, re, subprocess, sys, tempfile, ast

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
TABLE = [1, 2, 4, 5, 6, 9, 10, 13, 20, 24, 26, 28, 30, 34, 39, 45, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 64]
results = []

def check(name, cond, detail=""):
    results.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + (("   [" + detail + "]") if (detail and not cond) else ""), flush=True)

def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if p.returncode != 0:
        print(p.stdout[-2000:], p.stderr[-2000:])
        check("exit status 0 of %s" % " ".join(os.path.basename(c) for c in cmd[:2]), False, "exit status %d" % p.returncode)
    return p.stdout

def dict_after(text, prefix):
    for line in text.splitlines():
        if line.startswith(prefix):
            return ast.literal_eval(line[len(prefix):].strip().split(" total")[0])
    return None

def compile_c(src, exe, cwd):
    for cc in ("cc", "gcc", "clang"):
        try:
            p = subprocess.run([cc, "-O2", "-o", exe, src], cwd=cwd, capture_output=True, text=True)
        except FileNotFoundError:
            continue
        if p.returncode == 0:
            return True
    return False

SIZES = {3: 1, 4: 3, 5: 6, 6: 12, 7: 13, 8: 25, 9: 33, 10: 47, 11: 50, 12: 62, 13: 53, 14: 43, 15: 20, 16: 9}
MAX2D = {3: 3, 4: 5, 5: 6, 6: 9, 7: 10, 8: 13, 9: 16}
FPL = {1: 1, 2: 2, 3: 4, 4: 5, 5: 6, 6: 9, 7: 10, 8: 13, 9: 16}

def planar():
    d = os.path.join(HERE, "planar")
    with tempfile.TemporaryDirectory() as tmp:
        out = run([PY, "plan_grow.py", os.path.join(tmp, "a.json")], d)
        check("planar classification (plan_grow.py): 377 classes with sizes 1,3,6,...,9", dict_after(out, "classes per size:") == SIZES)
        check("planar classification (plan_grow.py): max |B| by N_3 = 3,5,6,9,10,13,16", dict_after(out, "2-dim: max N4 by N3:") == MAX2D)
        check("planar table (plan_grow.py): f_pl = 1,2,4,5,6,9,10,13,16", dict_after(out, "f_pl(k) = max_{j<=k} g(j):") == FPL)
        out = run([PY, "grow3.py", os.path.join(tmp, "b.json")], d)
        check("planar classification (grow3.py): 377 classes with sizes 1,3,6,...,9", dict_after(out, "classes per size:") == SIZES)
        check("planar classification (grow3.py): max |B| by N_3 = 3,5,6,9,10,13,16", dict_after(out, "2-dim max |B| = N_4 by N_3:") == MAX2D)
        check("planar table (grow3.py): f_pl = 1,2,4,5,6,9,10,13,16", dict_after(out, "f_pl = max_{j<=k} g(j):") == FPL)

SIZES5 = {3: 1, 4: 3, 5: 6, 6: 13, 7: 20, 8: 32, 9: 50, 10: 78, 11: 114, 12: 170, 13: 223, 14: 293, 15: 377, 16: 446, 17: 474,
          18: 403, 19: 277, 20: 133, 21: 43, 22: 5}
MAX5 = {3: 3, 4: 4, 5: 6, 6: 7, 7: 8, 8: 10, 9: 11, 10: 13, 11: 14, 12: 16, 13: 18, 14: 20, 15: 22}

def planar5():
    d = os.path.join(HERE, "planar5")
    for prog in ("grow_frames.py", "grow_triples.py"):
        out = run([PY, prog, "5", "15"], d)
        check("planar sets injective mod 5 with N_4 <= 15 (%s): 3161 classes with sizes 1,3,6,...,5" % prog,
              dict_after(out, "classes per size:") == SIZES5 and sum(SIZES5.values()) == 3161)
        check("planar sets injective mod 5 with N_4 <= 15 (%s): max |B| by N_4 = 3,4,6,...,22" % prog,
              dict_after(out, "max |B| by N_4:") == MAX5)
        check("planar sets injective mod 5 with N_4 <= 15 (%s): no violation of 16 |B| <= 25 N_4(B)" % prog,
              "violations of 16 |B| <= q^2 N_4(B): 0" in out.splitlines())
    check("planar sets injective mod 5: 2 max |B| <= 3 N_4 for N_4 = 3, ..., 15", all(2 * m <= 3 * j for j, m in MAX5.items()))

def sections():
    d = os.path.join(HERE, "sections")
    out = run([PY, "sec3.py", "30"], d)
    for alpha in (1, 2):
        geo = [l for l in out.splitlines() if l.startswith("caps (1,1) alpha=%d [geo noEcap]" % alpha)]
        occ = [l for l in out.splitlines() if l.startswith("caps (1,1) alpha=%d [OCC noEcap]" % alpha)]
        ok_geo = len(geo) == 1 and geo[0].endswith("nonempty: H=+3:1 offs cls=[(0, 1)] inT=[] | H=-3:1 offs cls=[(0, 1)] inT=[]")
        check("section check (sec3.py), alpha=%d: admissible only eta=+-3, b = (0,1) mod 3, |eta| <= 30" % alpha, ok_geo,
              geo[0] if geo else "missing line")
        check("section check (sec3.py), alpha=%d: none with the occupancy condition" % alpha,
              len(occ) == 1 and occ[0].endswith("nonempty: NONE"))
    # the second program sec_ref.py, and a comparison of the admissible pairs found by the two programs
    out2 = run([PY, "sec_ref.py", "30"], d)
    for alpha in (1, 2):
        check("section check (sec_ref.py), alpha=%d: ran to |eta| = 30 (control lines printed)" % alpha,
              "alpha=%d: translation control passed (200 random cases)" % alpha in out2.splitlines())
    for alpha in (1, 2):
        ref = {}
        for l in out2.splitlines():
            m = re.match(r"alpha=%d eta=(-?\d+): admissible b mod \|eta\| = (.*)$" % alpha, l)
            if m and ast.literal_eval(m.group(2)):
                good = ast.literal_eval(m.group(2))
                ref[int(m.group(1))] = (len(good), sorted({(x % 3, y % 3) for x, y in good}))
        check("section check (sec_ref.py), alpha=%d: admissible only eta=+-3, b = (0,1) mod 3, |eta| <= 30" % alpha,
              ref == {3: (1, [(0, 1)]), -3: (1, [(0, 1)])}, str(ref))
        first = {}
        geo = [l for l in out.splitlines() if l.startswith("caps (1,1) alpha=%d [geo noEcap]" % alpha)]
        if len(geo) == 1 and "nonempty: " in geo[0] and not geo[0].endswith("nonempty: NONE"):
            for row in geo[0].split("nonempty: ")[1].split(" | "):
                m = re.match(r"H=([+-]\d+):(\d+) offs cls=(\[.*?\]) inT=", row)
                if m:
                    first[int(m.group(1))] = (int(m.group(2)), ast.literal_eval(m.group(3)))
        check("section check, alpha=%d: sec3.py and sec_ref.py give the same admissible pairs" % alpha,
              len(geo) == 1 and bool(first) and first == ref, "%s / %s" % (first, ref))

def census():
    d = os.path.join(HERE, "census")
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "profiles")
        if not compile_c("profiles.c", exe, d):
            check("rich-plane lemma (profiles.c): compilation", False, "no C compiler found")
            return
        out = run([exe, "13", "16"], d)
    tuples, k = {}, None
    for line in out.splitlines():
        m = re.match(r"k=(\d+) subsets=", line)
        if m:
            k = int(m.group(1)); tuples[k] = []
        m = re.match(r"\s+\((\d+),(\d+),(\d+),(\d+),(\d+)\) W=", line)
        if m and k is not None:
            tuples[k].append(tuple(int(x) for x in m.groups()))
    expect = {13: {(0, 0), (1, 0), (0, 1), (0, 2)},
              14: {(0, 0), (1, 0), (0, 1), (0, 2), (1, 1)},
              15: {(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (2, 0), (0, 3)},
              16: {(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (2, 0), (0, 3), (1, 2)}}
    bound = {13: 4, 14: 6, 15: 9, 16: 13}
    for kk in (13, 14, 15, 16):
        T = tuples.get(kk, [])
        check("rich-plane lemma (profiles.c), k=%d: profiles (rho9, rho8)" % kk, {(a, b) for (a, b, c, e, x) in T} == expect[kk])
        w = max((4 * a + 5 * c + 2 * b + 2 * x for (a, b, c, e, x) in T), default=None)
        check("middle range bound (profiles.c), k=%d: max of 4 rho9 + 5 NC9 + 2 rho8 + 2 X8 = %d" % (kk, bound[kk]), w == bound[kk], str(w))
    nc15 = {(a, b) for (a, b, c, e, x) in tuples.get(15, []) if c > 0}
    nc16 = {(a, b) for (a, b, c, e, x) in tuples.get(16, []) if c > 0}
    check("rich-plane lemma (profiles.c): NC 9-planes at k=15 only in (1,0)", nc15 == {(1, 0)}, str(nc15))
    check("rich-plane lemma (profiles.c): NC 9-planes at k=16 only in (1,0), (1,1)", nc16 <= {(1, 0), (1, 1)}, str(nc16))
    x8 = {kk for kk in tuples for (a, b, c, e, x) in tuples[kk] if x > 0}
    check("rich-plane lemma (profiles.c): 8-planes with |O_1|,|O_2| >= 4 only at k=16", x8 <= {16}, str(x8))

C_PAPER = [2, 4, 8, 10, 12, 18, 20, 26, 32, 33, 34, 36, 37, 38, 41, 42, 45]

def family(full):
    d = os.path.join(HERE, "family")
    out = run([PY, "fam2.py"] + [str(t) for t in TABLE], d)
    line = [l for l in out.splitlines() if l.startswith("C_f closed form == definition:")]
    ok = False
    if line:
        rest = line[0][len("C_f closed form == definition:"):].strip()
        flag, lst = rest.split(" ", 1)
        C = ast.literal_eval(lst)
        ok = flag == "True" and C[1:18] == C_PAPER and all(c == 48 for c in C[18:])
    check("coset bound (fam2.py): C_T(1..17) = 2,4,8,...,42,45 by both formulas, C_T(k) = 48 for k >= 18", ok)
    res = [l for l in out.splitlines() if l.startswith("families")]
    check("family check (fam2.py): 14714 multisets, none above 64, only {18,9} at (48,16) equal to 64",
          bool(res) and res[0].strip() == "families 14714 | CS fails 0 [] | binding 1 [(64, (18, 9), (48, 16))]",
          res[0] if res else "missing line")
    if full:
        with tempfile.TemporaryDirectory() as tmp:
            exe = os.path.join(tmp, "fam")
            if not compile_c("fam.c", exe, d):
                check("family check (fam.c): compilation", False, "no C compiler found")
                return
            out = run([exe] + [str(t) for t in TABLE] + ["1", "2"], d)
        summ = [l for l in out.splitlines() if l.startswith("SUMMARY")]
        ok = bool(summ) and "CS_fail_families=0 " in summ[0] and "CS_binding_families=1 " in summ[0]
        bind = [l for l in out.splitlines() if "CS-BIND" in l]
        check("family check (fam.c): no multiset above 64, one multiset at 64", ok, summ[0] if summ else "missing summary")
        check("family check (fam.c): the multiset at 64 is {18,9} at (48,16)",
              len(bind) == 1 and bind[0].startswith("FAM (18,9) CSmax=64 at (48,16)"), bind[0] if bind else "none")

if __name__ == "__main__":
    full = "--all" in sys.argv
    family(full)
    sections()
    planar()
    planar5()
    census()
    print("ALL CHECKS PASSED" if all(results) else "SOME CHECKS FAILED")
    sys.exit(0 if all(results) else 1)
