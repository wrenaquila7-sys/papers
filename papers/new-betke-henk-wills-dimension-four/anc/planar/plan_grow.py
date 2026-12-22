# plan_grow.py: classification of all 2-dimensional lattice-convex sets B in Z^2 that are injective mod 4 (|B| = N_4(B)),
# up to affine unimodular equivalence, without any a priori bound on the size of the sets beyond |B| <= 16
# (Proposition 5.3 and Appendix A.1 of the paper).
#  * Every 2-dim lattice-convex B contains a unimodular triangle (a lattice triangle of least positive area with vertices in B
#    has no other lattice points, hence area 1/2 by Pick), and an affine unimodular map takes it to
#    T0 = {(0,0),(1,0),(0,1)}.
#  * Chain lemma (Lemma 5.2, anti-exchange of convex hulls): if A is lattice-convex and A < B (B lattice-convex), some
#    x in B\A has A+x lattice-convex. So every B is reached from T0 by adding one point at a time through lattice-convex
#    (and, if B is injective, injective) sets.
#  * Candidates (Lemma A.1): if S is 2-dim and S+x is lattice-convex, then l_e(x) >= -1 for every edge e of conv(S)
#    (l_e the primitive integer affine form vanishing on e, >= 0 on S): at lattice distance d >= 2 beyond an edge the
#    triangle conv(x, e) has a lattice point beyond the edge other than x (L(1-1/d) >= 1 if the edge has lattice length
#    L >= 2, Pick if L = 1).
#  * Lattice-convexity of S+x is then tested exactly by Pick: #(conv(S+x) cap Z^2) = Area + Bd/2 + 1 must equal |S| + 1.
#  * Canonical form: minimum, over all ordered unimodular triples (p0,p1,p2) of points of the set with p0 a vertex of the hull,
#    of the sorted image under the affine unimodular map sending them to (0,0),(1,0),(0,1).
# Output: number of classes per size, and max size (= N_4) per N_3, with the extremal classes listed (at most 20 per value
# of N_3 on the screen, all of them in the output file). Pure Python integers.
# Usage: python3 plan_grow.py [output.json]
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
    return lo[:-1] + up[:-1]   # CCW, strictly convex

def lattice_count(pts):
    """number of lattice points in conv(pts) for a 2-dim lattice polygon, by Pick (exact integers)."""
    H = hull(pts)
    n = len(H)
    if n < 3: return None
    a2 = 0; bd = 0
    for i in range(n):
        x1, y1 = H[i]; x2, y2 = H[(i+1) % n]
        a2 += x1*y2 - x2*y1
        bd += math.gcd(abs(x2-x1), abs(y2-y1))
    a2 = abs(a2)
    # I + B = A + B/2 + 1  ->  2(I+B) = a2 + bd + 2
    assert (a2 + bd) % 2 == 0
    return (a2 + bd + 2) // 2

def edge_forms(H):
    """primitive integer affine forms (a,b,c): a x + b y + c >= 0 on the polygon, = 0 on the edge."""
    F = []
    n = len(H)
    for i in range(n):
        (x1, y1), (x2, y2) = H[i], H[(i+1) % n]
        dx, dy = x2-x1, y2-y1
        g = math.gcd(abs(dx), abs(dy))
        a, b = -dy//g, dx//g          # inward normal for a CCW polygon
        c = -(a*x1 + b*y1)
        F.append((a, b, c))
    return F

def canon(S):
    # p0 runs over the vertices of conv(S) only: every lattice point of a 2-dim lattice polygon, in particular every vertex,
    # is a vertex of some unimodular triangle (unimodular triangulation of its lattice points), and affine unimodular maps
    # send vertices to vertices, so the minimum is still an invariant of the equivalence class.
    S = list(S)
    best = None
    V = hull(S)
    for p0 in V:
      for p1, p2 in permutations(S, 2):
        if p1 == p0 or p2 == p0: continue
        u = (p1[0]-p0[0], p1[1]-p0[1]); v = (p2[0]-p0[0], p2[1]-p0[1])
        det = u[0]*v[1] - u[1]*v[0]
        if det != 1 and det != -1: continue
        # inverse of M = [u v] (columns): M^-1 = (1/det) [[v1, -v0], [-u1, u0]]
        img = []
        for q in S:
            w0, w1 = q[0]-p0[0], q[1]-p0[1]
            img.append(((v[1]*w0 - v[0]*w1)*det, (-u[1]*w0 + u[0]*w1)*det))
        img.sort()
        t = tuple(img)
        if best is None or t < best: best = t
    return best

def n3(S): return len({(x % 3, y % 3) for x, y in S})
def n4(S): return len({(x % 4, y % 4) for x, y in S})

def main():
    t0 = time.time()
    T0 = canon([(0, 0), (1, 0), (0, 1)])
    level = {T0}
    allclasses = {3: level}
    stats = {}
    best = {}      # N3 -> (max size, list of canonical sets)
    def record(S):
        k = n3(S); m = len(S)
        if k not in best or m > best[k][0]: best[k] = (m, [S])
        elif m == best[k][0]: best[k][1].append(S)
    for S in level: record(S)
    n = 3
    ncand_total = 0
    while level:
        nxt = set()
        for S in level:
            Sset = set(S)
            used4 = {(x % 4, y % 4) for x, y in S}
            H = hull(S)
            F = edge_forms(H)
            # The canonical representative contains T0 = (0,0),(1,0),(0,1). If S+x = (X,Y) is lattice-convex with n+1 points,
            # Pick gives area(conv(S+x)) = I + Bd/2 - 1 <= (n+1) - 3/2 - 1 = n - 3/2, while conv(S+x) contains the triangles
            # x(0,0)(1,0), x(0,0)(0,1), x(1,0)(0,1) of areas |Y|/2, |X|/2, |X+Y-1|/2. Hence max(|X|,|Y|,|X+Y-1|) <= 2n - 3.
            assert (0, 0) in Sset and (1, 0) in Sset and (0, 1) in Sset
            Rb = 2 * len(S) - 3
            cands = []
            for X in range(-Rb, Rb + 1):
                for Y in range(-Rb, Rb + 1):
                    if abs(X + Y - 1) > Rb or (X, Y) in Sset: continue
                    ok = True
                    for a, b, c in F:
                        if a*X + b*Y + c < -1: ok = False; break
                    if ok: cands.append((X, Y))
            for x in cands:
                ncand_total += 1
                if (x[0] % 4, x[1] % 4) in used4: continue
                T = list(S) + [x]
                if lattice_count(T) != len(T): continue
                nxt.add(canon(T))
        n += 1
        level = nxt
        if level:
            allclasses[n] = level
            for S in level: record(S)
        stats[n] = len(level)
        print(f"size {n}: {len(level)} classes  (elapsed {time.time()-t0:.1f}s)", flush=True)
    print("classes per size:", {k: len(v) for k, v in allclasses.items()})
    print("candidates examined:", ncand_total)
    # 1-dim injective sets: segments of n <= 4 points (N3 = min(n,3), N4 = n). 0-dim: one point.
    one_dim = {1: 1, 2: 2, 3: 4}
    print("2-dim: max N4 by N3:", {k: best[k][0] for k in sorted(best)})
    table = {}
    for k in range(1, 10):
        g2 = best[k][0] if k in best else 0
        g1 = one_dim.get(k, 0)
        table[k] = max(g1, g2)
    cum = {}; run = 0
    for k in range(1, 10): run = max(run, table[k]); cum[k] = run
    print("g(k) = max over injective sets with N3 = k (1- and 2-dim):", table)
    print("f_pl(k) = max_{j<=k} g(j):", cum)
    for k in sorted(best):
        m, L = best[k]
        print(f"extremal 2-dim classes N3={k} N4={m}: {len(L)}")
        for S in sorted(L)[:20]: print("   ", list(S))
    out = {"classes_per_size": {k: len(v) for k, v in allclasses.items()},
           "max2d": {k: best[k][0] for k in best}, "g": table, "f_pl": cum,
           "extremal": {k: [list(map(list, S)) for S in sorted(best[k][1])] for k in best}}
    json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else "plan_grow_out.json", "w"), indent=1)

main()
