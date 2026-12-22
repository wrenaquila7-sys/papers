# grow_frames.py: classification of the 2-dimensional lattice-convex sets B in Z^2 that are injective mod q (|B| = N_q(B))
# and meet at most CAP classes mod 4, up to affine unimodular equivalence, and a check of the inequality
# 16 |B| <= q^2 N_4(B) on every class. The paper uses q = 5 and CAP = 15 (Proposition 10.7, Remark 10.8, Appendix A.2).
#  * Every 2-dim lattice-convex B contains a unimodular triangle (a lattice triangle of least positive area with vertices
#    in B has no other lattice points, hence area 1/2 by Pick), and an affine unimodular map takes it to
#    T0 = {(0,0),(0,1),(1,0)}.
#  * Chain lemma (Lemma 5.2): if A < B are lattice-convex, some x in B\A has A+x lattice-convex. So every B is reached
#    from T0 by adding one point at a time through 2-dim lattice-convex subsets of B. These subsets are injective mod q
#    and meet at most CAP classes mod 4 if B does, so the level-by-level generation below is complete.
#  * Candidates (Lemma A.1): if S is 2-dim and S+x is lattice-convex with x outside S, then l_e(x) >= -1 for every edge e
#    of conv(S), with equality for at least one edge (l_e is the primitive integer affine form that vanishes on e and is
#    >= 0 on S).
#    The region {l_e >= -1 for all e} is a bounded polygon, and its bounding box is computed exactly from the pairwise
#    intersections of the shifted edge lines (rational arithmetic).
#  * Lattice-convexity of S+x is tested exactly by Pick: the number of lattice points of conv(S+x) must be |S| + 1.
#  * Canonical form: the least sorted image over the frames given by a vertex v of the hull and an ordering of its two
#    edges. The map sends v to (0,0), the primitive direction of the first edge to (1,0), the set into the upper half
#    plane, and the primitive direction of the second edge to (a, b) with 0 <= a < b.
#  * At the end every stored class is examined again: the lattice points of its hull are listed by a direct scan of the
#    bounding box (not by Pick) and compared with the set, and injectivity mod q, the cap and the inequality are tested.
#    Every stored set is two-dimensional by construction (pick_count asserts a positive area).
# Exact integer and rational arithmetic only (Python standard library).
# Usage: python3 grow_frames.py [q [CAP [output.json]]]        defaults: q = 5, CAP = 15, no output file
import sys, json, time
from math import gcd, floor, ceil
from fractions import Fraction

def cross(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def hull(pts):
    """Vertices of the convex hull in counterclockwise order, without collinear points."""
    P = sorted(set(pts))
    if len(P) <= 1:
        return P
    lower, upper = [], []
    for p in P:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(P):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]

def pick_count(H):
    """Number of lattice points of the polygon with vertex list H (at least 3 vertices), by Pick's formula."""
    n = len(H)
    a2 = 0
    bd = 0
    for i in range(n):
        x1, y1 = H[i]
        x2, y2 = H[(i+1) % n]
        a2 += x1*y2 - x2*y1
        bd += gcd(abs(x2-x1), abs(y2-y1))
    assert a2 > 0 and (a2 + bd) % 2 == 0
    return (a2 + bd + 2) // 2          # I + B = A + B/2 + 1

def edge_forms(H):
    """Primitive integer affine forms (a, b, c) with a x + b y + c = 0 on an edge and >= 0 on the polygon."""
    F = []
    n = len(H)
    for i in range(n):
        (x1, y1), (x2, y2) = H[i], H[(i+1) % n]
        dx, dy = x2-x1, y2-y1
        g = gcd(abs(dx), abs(dy))
        a, b = -dy//g, dx//g
        F.append((a, b, -(a*x1 + b*y1)))
    return F

def candidates(H):
    """Lattice points x with l_e(x) >= -1 for every edge form and l_e(x) = -1 for at least one."""
    F = edge_forms(H)
    vx, vy = [], []
    m = len(F)
    for i in range(m):
        for j in range(i+1, m):
            a1, b1, c1 = F[i]
            a2, b2, c2 = F[j]
            det = a1*b2 - a2*b1
            if det == 0:
                continue
            r1, r2 = -1 - c1, -1 - c2
            x = Fraction(r1*b2 - r2*b1, det)
            y = Fraction(a1*r2 - a2*r1, det)
            if all(a*x + b*y + c >= -1 for (a, b, c) in F):
                vx.append(x)
                vy.append(y)
    assert vx
    out = []
    for x in range(floor(min(vx)), ceil(max(vx)) + 1):
        for y in range(floor(min(vy)), ceil(max(vy)) + 1):
            if min(a*x + b*y + c for (a, b, c) in F) == -1:
                out.append((x, y))
    return out

def egcd(a, b):
    """(g, s, t) with s a + t b = g = gcd(a, b) >= 0."""
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, s, t = egcd(b, a % b)
    return (g, t, s - (a // b) * t)

def prim(v):
    g = gcd(abs(v[0]), abs(v[1]))
    return (v[0]//g, v[1]//g)

def canon(S, H):
    best = None
    n = len(H)
    for i in range(n):
        v = H[i]
        for (j, k) in ((i+1, i-1), (i-1, i+1)):
            a = prim((H[j % n][0]-v[0], H[j % n][1]-v[1]))
            c = prim((H[k % n][0]-v[0], H[k % n][1]-v[1]))
            g, s, t = egcd(a[0], a[1])
            assert g == 1 and a[0]*s + a[1]*t == 1
            # the matrix [[s, t], [-a1, a0]] has determinant 1 and sends a to (1, 0)
            c1, c2 = s*c[0] + t*c[1], -a[1]*c[0] + a[0]*c[1]
            sg = 1 if c2 > 0 else -1
            c2 *= sg
            assert c2 > 0
            sh = c1 // c2                  # the shear x -> x - sh*y puts the second direction into 0 <= a < b
            img = []
            for p in S:
                w0, w1 = p[0]-v[0], p[1]-v[1]
                u0, u1 = s*w0 + t*w1, sg*(-a[1]*w0 + a[0]*w1)
                img.append((u0 - sh*u1, u1))
            img = tuple(sorted(img))
            if best is None or img < best:
                best = img
    return best

def classes_mod(S, q):
    return {(x % q, y % q) for (x, y) in S}

def scan_points(S):
    """Lattice points of conv(S) by a direct scan of the bounding box (S two-dimensional)."""
    H = hull(S)
    n = len(H)
    xs = [p[0] for p in H]
    ys = [p[1] for p in H]
    return [(x, y) for x in range(min(xs), max(xs)+1) for y in range(min(ys), max(ys)+1)
            if all(cross(H[i], H[(i+1) % n], (x, y)) >= 0 for i in range(n))]

def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 15
    outfile = sys.argv[3] if len(sys.argv) > 3 else None
    t0 = time.time()
    T0 = ((0, 0), (0, 1), (1, 0))
    level = {canon(T0, hull(T0))}
    levels = {3: sorted(level)}
    n = 3
    while level:
        nxt = set()
        for S in level:
            used = classes_mod(S, q)
            for x in candidates(hull(S)):
                if (x[0] % q, x[1] % q) in used:
                    continue
                S2 = S + (x,)
                H2 = hull(S2)
                if pick_count(H2) != n + 1:
                    continue
                if len(classes_mod(S2, 4)) > cap:
                    continue
                nxt.add(canon(S2, H2))
        n += 1
        level = nxt
        if level:
            levels[n] = sorted(level)
        print("size %d: %d classes  (elapsed %.1fs)" % (n, len(level), time.time() - t0), flush=True)
    per = {k: len(v) for k, v in levels.items()}
    print("classes per size:", per, "total", sum(per.values()))
    # second pass over the stored classes
    viol = 0
    maxsize = {}
    for k, L in levels.items():
        for S in L:
            assert len(set(S)) == k and sorted(scan_points(S)) == sorted(S)       # lattice-convex
            assert len(classes_mod(S, q)) == k                                    # injective mod q
            n4 = len(classes_mod(S, 4))
            assert n4 <= cap
            maxsize[n4] = max(maxsize.get(n4, 0), k)
            if 16 * k > q * q * n4:
                viol += 1
    print("max |B| by N_4:", dict(sorted(maxsize.items())))
    print("floor(q^2 N_4/16):", {k: (q*q*k) // 16 for k in sorted(maxsize)})
    print("violations of 16 |B| <= q^2 N_4(B):", viol)
    if outfile:
        json.dump({"q": q, "cap": cap, "classes": {str(k): [list(map(list, S)) for S in L] for k, L in levels.items()}},
                  open(outfile, "w"))

main()
