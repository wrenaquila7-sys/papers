# grow3.py: an independently written classification of the 2-dimensional lattice-convex sets B in Z^2 that are injective
# mod 4 (|B| = N_4(B)), up to affine unimodular equivalence (Proposition 5.3 and Appendix A.1 of the paper). It does not
# use Pick's formula to test lattice-convexity, and it takes its candidates from a fixed box instead of the candidate
# conditions of plan_grow.py.
#  * lattice-convexity is DECIDED by exact enumeration of the lattice points of conv(S+x) (row scan with integer
#    floor/ceil per edge), not by Pick.
#  * canonical form: lexicographic minimum over the "vertex-edge Hermite frames": vertex p0 of conv(B), one of its two edges
#    (primitive direction e1 -> (1,0), polygon -> upper half plane), shear fixed by putting the other edge's primitive
#    direction in the form (a, b) with 0 <= a < b. The stabiliser of these conditions is trivial, so the family of frames is
#    equivariant and the minimum is a complete invariant.
#  * candidates: EVERY lattice point of the box [-27,27]^2 (in canonical coordinates) not in S and of unused class mod 4.
#    Justification: an injective lattice-convex set has <= 16 points, so by Pick its hull has area <= 16 - 3/2 - 1
#    = 13.5. The canonical image contains (0,0), (1,0), (a,b) (0 <= a < b), so every point (X,Y) of a superset satisfies
#    |Y| <= 27 and |aY - bX| <= 27, hence |X| <= 27(1+a)/b <= 27.
#  * completeness: anti-exchange (every lattice-convex B containing the unimodular triangle T is reached from T by adding
#    one point at a time through lattice-convex subsets of B, which are injective if B is). Every 2-dim lattice-convex set
#    contains a unimodular triangle. Termination because an injective set has <= 16 points.
# Usage: python3 grow3.py output.json
import sys, time, json
from math import gcd

def cr(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def hull(P):
    P = sorted(set(P))
    if len(P) < 3: return P
    lo, up = [], []
    for p in P:
        while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up) >= 2 and cr(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    H = lo[:-1] + up[:-1]
    return H   # CCW, strictly convex (fewer than 3 vertices means collinear)

def ceil_div(a, b):   # b > 0
    return -((-a) // b)

def count_lattice(H, cap):
    """exact number of lattice points in the convex polygon with CCW vertex list H (len >= 3), or a number above cap
    as soon as the count exceeds cap."""
    ys = [p[1] for p in H]
    tot = 0
    m = len(H)
    E = [(H[i], H[(i+1) % m]) for i in range(m)]
    for y in range(min(ys), max(ys)+1):
        lo, hi = -10**9, 10**9
        ok = True
        for (p, q) in E:
            dx, dy = q[0]-p[0], q[1]-p[1]
            # inside: dx*(y-py) - dy*(x-px) >= 0  <=>  dy*x <= dx*(y-py) + dy*px
            rhs = dx*(y-p[1]) + dy*p[0]
            if dy > 0:
                hi = min(hi, rhs // dy)
            elif dy < 0:
                lo = max(lo, ceil_div(-rhs, -dy))
            else:
                if dx*(y-p[1]) < 0: ok = False; break
        if not ok or lo > hi: continue
        tot += hi - lo + 1
        if tot > cap: return tot
    return tot

def ext_euclid(a, b):
    if b == 0: return (1 if a >= 0 else -1), 0
    x, y = ext_euclid(b, a % b)
    return y, x - (a // b) * y

def prim(v):
    g = gcd(abs(v[0]), abs(v[1])); return (v[0]//g, v[1]//g)

def det(u, v): return u[0]*v[1] - u[1]*v[0]

def frame_image(S, p0, e1, other, sign):
    # find e2 with det(e1, e2) = sign. Coordinates: w = a e1 + b e2, with the polygon in b >= 0
    s, t = ext_euclid(e1[0], e1[1])           # s*e1x + t*e1y = 1 (e1 primitive)
    e2 = (-t, s)                               # det(e1, e2) = e1x*s - e1y*(-t) = 1
    if sign < 0: e2 = (t, -s)                  # det = -1
    d = det(e1, e2)                            # = sign
    def coords(w):
        # w = a e1 + b e2: b = det(e1, w)/d, a = det(w, e2)/d
        return (det(w, e2)*d, det(e1, w)*d)
    ou = coords(other)
    assert ou[1] > 0, (S, p0, e1, other, sign, ou)
    tsh = ou[0] // ou[1]                       # shear a -> a - tsh*b puts other into [0, b)
    img = []
    for q in S:
        a, b = coords((q[0]-p0[0], q[1]-p0[1]))
        assert b >= 0
        img.append((a - tsh*b, b))
    img.sort()
    return tuple(img)

def canon(S):
    H = hull(S)
    assert len(H) >= 3
    m = len(H); best = None
    for i in range(m):
        p0 = H[i]; nx = H[(i+1) % m]; pv = H[(i-1) % m]
        en = prim((nx[0]-p0[0], nx[1]-p0[1])); ep = prim((pv[0]-p0[0], pv[1]-p0[1]))
        c1 = frame_image(S, p0, en, ep, +1)    # polygon left of en
        c2 = frame_image(S, p0, ep, en, -1)    # polygon right of ep
        for c in (c1, c2):
            if best is None or c < best: best = c
    return best

def n3(S): return len({(x % 3, y % 3) for x, y in S})
def n4(S): return len({(x % 4, y % 4) for x, y in S})

def main():
    t0 = time.time(); R = 27
    T0 = canon([(0, 0), (1, 0), (0, 1)])
    level = {T0}; levels = {3: level}; n = 3; tests = 0
    while level:
        nxt = set()
        for S in level:
            Sset = set(S); used4 = {(x % 4, y % 4) for x, y in S}
            assert (0, 0) in Sset and (1, 0) in Sset
            for X in range(-R, R+1):
                for Y in range(-R, R+1):
                    if (X, Y) in Sset or (X % 4, Y % 4) in used4: continue
                    T = list(S) + [(X, Y)]
                    H = hull(T)
                    tests += 1
                    if count_lattice(H, n+1) != n+1: continue
                    nxt.add(canon(T))
        n += 1; level = nxt
        if level: levels[n] = level
        print(f"size {n}: {len(level)} classes  tests so far {tests}  ({time.time()-t0:.1f}s)", flush=True)
    per = {k: len(v) for k, v in levels.items()}
    print("classes per size:", per, "total", sum(per.values()))
    best = {}
    for k, L in levels.items():
        for S in L:
            j = n3(S); assert n4(S) == len(S)
            best[j] = max(best.get(j, 0), len(S))
    print("2-dim max |B| = N_4 by N_3:", dict(sorted(best.items())))
    g = {j: max(best.get(j, 0), {1: 1, 2: 2, 3: 4}.get(j, 0)) for j in range(1, 10)}
    print("g (with collinear 1,2,4):", g)
    run = 0; fpl = {}
    for j in range(1, 10): run = max(run, g[j]); fpl[j] = run
    print("f_pl = max_{j<=k} g(j):", fpl)
    json.dump({str(k): sorted(map(list, (map(list, S) for S in L))) for k, L in levels.items()},
              open(sys.argv[1], "w"))
main()
