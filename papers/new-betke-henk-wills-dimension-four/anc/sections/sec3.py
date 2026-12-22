# sec3.py: the section check (Proposition 5.11 and Appendix A.3 of the paper).
# Plane coordinates (y1, y2) in the basis (h, m) of M_Pi, height eta along n1. T = conv{(0,0),(3,0),(alpha,3)}, alpha = 1, 2.
# An E-point b (height H = 0 mod 3, H != 0, H is eta in the paper) with offset (b1, b2) mod |H|.
# VALID(H, b) iff for every j strictly between 0 and H:
#   j = 1 mod 3: number of lattice points of the section <= c1,
#   j = 2 mod 3: number of lattice points of the section <= c2,
#   j = 0 mod 3: every lattice point p of the section is VALID(j, p mod |j|)   [no cap on their number]
#   variant OCC: in addition every E-point (b itself and the recursive ones) must lie in the class mod 3 of a lattice point
#   of T (not used in the paper).
#   variant Ecap3: in addition at most 3 lattice points in sections at heights j = 0 mod 3 (not used in the paper, and
#   never binding).
# Section at height j: p in S_j iff u = |H| p - |j| b lies in (|H| - |j|) T, T = {y >= 0, 3x - alpha y >= 0, 3x + (3-alpha) y <= 9}.
# The paper uses the caps (1,1) (at most one point at every height not divisible by 3). The caps (2,1) and (1,2) are printed
# for comparison only.
# Usage: python3 sec3.py [HMAX]   (default HMAX = 30)
import sys
from fractions import Fraction
def in_DT(u, D, alpha):
    return u[1] >= 0 and 3*u[0] - alpha*u[1] >= 0 and 3*u[0] + (3 - alpha)*u[1] <= 9*D
def section(alpha, H, b, j):
    aH, aj = abs(H), abs(j); D = aH - aj
    lo0 = (aj*b[0]) // aH - 1; hi0 = (3*D + aj*b[0]) // aH + 1
    lo1 = (aj*b[1]) // aH - 1; hi1 = (3*D + aj*b[1]) // aH + 1
    return [(x, y) for x in range(lo0, hi0+1) for y in range(lo1, hi1+1)
            if in_DT((aH*x - aj*b[0], aH*y - aj*b[1]), D, alpha)]
def Tclasses(alpha):
    return {(x % 3, y % 3) for x in range(4) for y in range(4) if in_DT((x, y), 1, alpha)}
def run(alpha, c1, c2, HMAX, occ=False, ecap=None):
    Tc = Tclasses(alpha); valid = {}
    order = []
    for a in range(3, HMAX+1, 3):
        order += [a, -a]
    for H in order:
        aH = abs(H); sg = 1 if H > 0 else -1; V = set()
        for b0 in range(aH):
            for b1 in range(aH):
                if occ and (b0 % 3, b1 % 3) not in Tc: continue
                ok = True
                for jj in range(1, aH):
                    j = sg*jj; pts = section(alpha, H, (b0, b1), j); r = j % 3
                    if r == 1 and len(pts) > c1: ok = False; break
                    if r == 2 and len(pts) > c2: ok = False; break
                    if r == 0:
                        if ecap is not None and len(pts) > ecap: ok = False; break
                        if any((p[0] % jj, p[1] % jj) not in valid[j] for p in pts): ok = False; break
                if ok: V.add((b0, b1))
        valid[H] = V
    return valid, Tc
HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
for (c1, c2, label) in [(1, 1, "caps (1,1)"), (2, 1, "caps (2,1): 2 on the residue +1 side"), (1, 2, "caps (1,2) (mirror)")]:
    for alpha in (1, 2):
        for occ, ecap in [(False, None), (False, 3), (True, None)]:
            valid, Tc = run(alpha, c1, c2, HMAX, occ, ecap)
            tag = ("OCC " if occ else "geo ") + ("Ecap3" if ecap else "noEcap")
            rows = []
            for H in sorted(valid, key=lambda h: (abs(h), -h)):
                if valid[H]:
                    cl = sorted({(x % 3, y % 3) for x, y in valid[H]})
                    rows.append(f"H={H:+d}:{len(valid[H])} offs cls={cl} inT={[c for c in cl if c in Tc]}")
            print(f"{label} alpha={alpha} [{tag}] Tclasses={sorted(Tc)}  nonempty: {' | '.join(rows) if rows else 'NONE'}", flush=True)
