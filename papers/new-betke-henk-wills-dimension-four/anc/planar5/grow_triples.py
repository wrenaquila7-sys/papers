# grow_triples.py: a second classification of the 2-dimensional lattice-convex sets B in Z^2 that are injective mod q and
# meet at most CAP classes mod 4, up to affine unimodular equivalence (the paper uses q = 5 and CAP = 15, Proposition 10.7,
# Remark 10.8 and Appendix A.2). It is the program planar/plan_grow.py with the modulus as a parameter. Its candidates and its
# canonical form differ from those of grow_frames.py.
#  * Growth from T0 = {(0,0),(1,0),(0,1)} one point at a time (unimodular triangle and chain lemma, as in plan_grow.py).
#  * Candidates x = (X, Y) for a set S of n points that contains T0: all lattice points outside S with
#    max(|X|, |Y|, |X+Y-1|) <= 2n - 3 and l_e(x) >= -1 for every edge e of conv(S). The first condition is necessary
#    because by Pick the area of conv(S+x) is at most (n+1) - 3/2 - 1, and this hull contains the triangles spanned by x
#    and the three edges of T0, of areas |Y|/2, |X|/2 and |X+Y-1|/2.
#  * Lattice-convexity of S+x is tested exactly by Pick.
#  * Canonical form: the least sorted image over all ordered unimodular triples (p0, p1, p2) of points of the set with p0 a
#    vertex of the hull, under the affine unimodular map sending them to (0,0), (1,0), (0,1).
# Exact integer arithmetic only (Python standard library).
# Usage: python3 grow_triples.py [q [CAP [output.json]]]        defaults: q = 5, CAP = 15, no output file
import sys, math, time, json
from itertools import permutations

def hull(pts):
    P = sorted(set(pts))
    if len(P) <= 2: return P
    def cr(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
    lo = []
    for p in P:
        while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    up = []
    for p in reversed(P):
        while len(up) >= 2 and cr(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]   # counterclockwise, strictly convex

def lattice_count(H):
    """number of lattice points of the lattice polygon with vertex list H, by Pick (exact integers)."""
    n = len(H)
    if n < 3: return None
    a2 = 0; bd = 0
    for i in range(n):
        x1, y1 = H[i]; x2, y2 = H[(i+1) % n]
        a2 += x1*y2 - x2*y1
        bd += math.gcd(abs(x2-x1), abs(y2-y1))
    a2 = abs(a2)
    assert (a2 + bd) % 2 == 0
    return (a2 + bd + 2) // 2          # I + B = A + B/2 + 1

def edge_forms(H):
    """primitive integer affine forms (a,b,c): a x + b y + c >= 0 on the polygon, = 0 on the edge."""
    F = []
    n = len(H)
    for i in range(n):
        (x1, y1), (x2, y2) = H[i], H[(i+1) % n]
        dx, dy = x2-x1, y2-y1
        g = math.gcd(abs(dx), abs(dy))
        a, b = -dy//g, dx//g          # inward normal for a counterclockwise polygon
        F.append((a, b, -(a*x1 + b*y1)))
    return F

def canon(S, V):
    # p0 runs over the vertices V of conv(S) only. Every vertex of a 2-dim lattice polygon is a vertex of a unimodular
    # triangle with vertices among its lattice points, and affine unimodular maps send vertices to vertices, so the minimum
    # is an invariant of the equivalence class.
    best = None
    for p0 in V:
        for p1, p2 in permutations(S, 2):
            if p1 == p0 or p2 == p0: continue
            u0, u1 = p1[0]-p0[0], p1[1]-p0[1]
            v0, v1 = p2[0]-p0[0], p2[1]-p0[1]
            det = u0*v1 - u1*v0
            if det != 1 and det != -1: continue
            img = sorted(((v1*(q[0]-p0[0]) - v0*(q[1]-p0[1]))*det, (-u1*(q[0]-p0[0]) + u0*(q[1]-p0[1]))*det) for q in S)
            t = tuple(img)
            if best is None or t < best: best = t
    return best

def main():
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 15
    outfile = sys.argv[3] if len(sys.argv) > 3 else None
    t0 = time.time()
    T0 = [(0, 0), (1, 0), (0, 1)]
    level = {canon(T0, hull(T0))}
    levels = {3: level}
    n = 3
    while level:
        nxt = set()
        for S in level:
            Sset = set(S)
            assert (0, 0) in Sset and (1, 0) in Sset and (0, 1) in Sset
            usedq = {(x % q, y % q) for x, y in S}
            used4 = {(x % 4, y % 4) for x, y in S}
            F = edge_forms(hull(S))
            Rb = 2 * n - 3
            for X in range(-Rb, Rb + 1):
                for Y in range(-Rb, Rb + 1):
                    if abs(X + Y - 1) > Rb or (X, Y) in Sset or (X % q, Y % q) in usedq: continue
                    if len(used4) == cap and (X % 4, Y % 4) not in used4: continue
                    ok = True
                    for a, b, c in F:
                        if a*X + b*Y + c < -1: ok = False; break
                    if not ok: continue
                    T = list(S) + [(X, Y)]
                    H = hull(T)
                    if lattice_count(H) != n + 1: continue
                    nxt.add(canon(T, H))
        n += 1
        level = nxt
        if level: levels[n] = level
        print("size %d: %d classes  (elapsed %.1fs)" % (n, len(level), time.time() - t0), flush=True)
    per = {k: len(v) for k, v in levels.items()}
    print("classes per size:", per, "total", sum(per.values()))
    viol = 0; maxsize = {}
    for k, L in levels.items():
        for S in L:
            assert len({(x % q, y % q) for x, y in S}) == k
            n4 = len({(x % 4, y % 4) for x, y in S})
            assert n4 <= cap
            maxsize[n4] = max(maxsize.get(n4, 0), k)
            if 16 * k > q * q * n4: viol += 1
    print("max |B| by N_4:", dict(sorted(maxsize.items())))
    print("violations of 16 |B| <= q^2 N_4(B):", viol)
    if outfile:
        json.dump({"q": q, "cap": cap, "classes": {str(k): sorted(list(map(list, S)) for S in L) for k, L in levels.items()}},
                  open(outfile, "w"))

main()
