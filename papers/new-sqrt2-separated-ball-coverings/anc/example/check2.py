#!/usr/bin/env python3
"""Independent exact verifier for the example certificates (written from the format description only).

Usage: python3 check2.py DIR NAME [NAME ...]

All decisions are made in exact integer / Fraction arithmetic.  Floats are used only
for printed diagnostics (decimal renderings, dihedral-angle sums).

Coordinates are kept in "integer units" (real coordinate * DEN).  A squared length d2
in integer units is d2/DEN^2 in real units.

What is proved for a certificate that passes (see the argument in the docstrings of
the individual checks):
  (A) labels: every row has 4 valid site labels; sites pairwise distinct mod L
      (follows from separation > 0);
  (B) every row nondegenerate;
  (C) for every row, every point q of P that is not one of its 4 vertices satisfies
      |q-c|^2 > R^2 (strict), the 4 vertices satisfy = R^2; candidate points are
      enumerated with a rigorous lattice box bound (see ball_candidates);
  (D) rows pairwise distinct modulo the lattice;
  (E) sum of |det| over rows == 6 |det L|  (volume of the cell);
  (F) every site occurs as a vertex.
From (B),(C): any two tetrahedra of the family meet in a common face (lifting argument);
with (D),(E): they cover R^3 (measure argument); with (F): vertex set is P; uniqueness
of the Delaunay triangulation follows from (C) and covering.
"""
import sys, os, math, itertools
from fractions import Fraction as Fr
from collections import defaultdict


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def read_cert(d, name):
    with open(os.path.join(d, name + '.xyz')) as f:
        rows = [ln.split() for ln in f if ln.strip()]
    assert len(rows[0]) == 1, 'line 1 must be DEN'
    den = int(rows[0][0])
    assert den > 0
    for r in rows[1:]:
        assert len(r) == 3, ('bad xyz line', r)
    P = [tuple(int(t) for t in r) for r in rows[1:4]]
    X = [tuple(int(t) for t in r) for r in rows[4:]]
    tets = []
    with open(os.path.join(d, name + '.tet')) as f:
        for ln in f:
            if not ln.strip():
                continue
            t = [int(z) for z in ln.split()]
            assert len(t) == 16, ('bad tet line', ln)
            tets.append(tuple((t[4 * k], (t[4 * k + 1], t[4 * k + 2], t[4 * k + 3])) for k in range(4)))
    return den, P, X, tets


class Cert:
    def __init__(self, den, P, X, tets):
        self.den, self.P, self.X, self.tets = den, P, X, tets
        self.n = len(X)
        self.detL = det3(*P)
        assert self.detL != 0, 'period vectors dependent'
        # Gram matrix G = L^T L with L = [P1 P2 P3] (columns); its inverse, exact.
        G = [[Fr(dot(P[i], P[j])) for j in range(3)] for i in range(3)]
        self.Ginv = inv3(G)
        # L^{-1} exact: rows of inverse of column matrix L
        Lmat = [[Fr(P[j][i]) for j in range(3)] for i in range(3)]  # Lmat[i][j] = P_j[i]
        self.Linv = inv3(Lmat)

    def pt(self, lab):
        i, s = lab
        x = self.X[i]
        P = self.P
        return (x[0] + s[0] * P[0][0] + s[1] * P[1][0] + s[2] * P[2][0],
                x[1] + s[0] * P[0][1] + s[1] * P[1][1] + s[2] * P[2][1],
                x[2] + s[0] * P[0][2] + s[1] * P[1][2] + s[2] * P[2][2])

    def ball_candidates(self, center, rad2):
        """All labels (j, s) with |x_j + L s - center|^2 <= rad2 are contained in the
        returned list (center: tuple of Fractions or ints, rad2: Fraction, integer units).

        Bound: y = x_j + L s - center, |y| <= r.  s - s0 = L^{-1} y with
        s0 = L^{-1}(center - x_j), so |(s - s0)_k| <= |row_k(L^{-1})| r and
        |row_k(L^{-1})|^2 = (L^{-1} L^{-T})_{kk} = ((L^T L)^{-1})_{kk} = Ginv[k][k].
        Hence (s_k - s0_k)^2 <= rad2 * Ginv[k][k] =: B_k, and every integer s_k lies in
        [floor(s0_k) - isqrt(ceil(B_k)) - 1, ceil(s0_k) + isqrt(ceil(B_k)) + 1]
        (since sqrt(B_k) <= sqrt(ceil B_k) < isqrt(ceil B_k) + 1).  Exact integers only.
        """
        out = []
        Bk = [Fr(rad2) * self.Ginv[k][k] for k in range(3)]
        w = [math.isqrt(math.ceil(B)) + 1 for B in Bk]
        for j in range(self.n):
            dvec = [Fr(center[t]) - self.X[j][t] for t in range(3)]
            s0 = [sum(self.Linv[k][t] * dvec[t] for t in range(3)) for k in range(3)]
            rng = [range(math.floor(s0[k]) - w[k], math.ceil(s0[k]) + w[k] + 1) for k in range(3)]
            for s in itertools.product(*rng):
                # exact pre-filter on the box condition (harmless: only discards points
                # that provably lie outside the ball)
                if all((s[k] - s0[k]) ** 2 <= Bk[k] for k in range(3)):
                    out.append((j, s))
        return out


def inv3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    D = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    assert D != 0
    adj = [[e * i - f * h, -(b * i - c * h), b * f - c * e],
           [-(d * i - f * g), a * i - c * g, -(a * f - c * d)],
           [d * h - e * g, -(a * h - b * g), a * e - b * d]]
    return [[Fr(adj[r][s]) / D for s in range(3)] for r in range(3)]


def circum(v):
    """Exact circumcentre (tuple of Fractions) and squared circumradius of 4 points."""
    a = [sub(v[k], v[0]) for k in (1, 2, 3)]
    rhs = [Fr(dot(v[k], v[k]) - dot(v[0], v[0]), 2) for k in (1, 2, 3)]
    D = det3(*a)
    assert D != 0
    # Cramer: solve a_k . c = rhs_k
    cols = list(zip(*a))
    def repl(col):
        m = [list(cols[0]), list(cols[1]), list(cols[2])]
        m[col] = rhs
        # m are columns; det of matrix with columns m
        rows_ = list(zip(*m))
        return (rows_[0][0] * (rows_[1][1] * rows_[2][2] - rows_[1][2] * rows_[2][1])
                - rows_[0][1] * (rows_[1][0] * rows_[2][2] - rows_[1][2] * rows_[2][0])
                + rows_[0][2] * (rows_[1][0] * rows_[2][1] - rows_[1][1] * rows_[2][0]))
    c = tuple(Fr(repl(t)) / D for t in range(3))
    for k in range(4):
        pass
    R2 = sum((v[0][t] - c[t]) ** 2 for t in range(3))
    for k in range(1, 4):
        assert sum((v[k][t] - c[t]) ** 2 for t in range(3)) == R2
    return c, R2


def canon(tet):
    """Canonical form of a labelled tetrahedron modulo the lattice."""
    best = None
    for (_, s0) in tet:
        f = tuple(sorted((i, sub(s, s0)) for (i, s) in tet))
        if best is None or f < best:
            best = f
    return best


def fmt(fr, nd=9):
    return f"{float(fr):.{nd}f}"


def check(d, name, log):
    den, P, X, tets = read_cert(d, name)
    C = Cert(den, P, X, tets)
    D2 = den * den
    ok = {}
    log(f"===== {name}: DEN={den}, sites={C.n}, rows={len(tets)}, det(L)={C.detL} "
        f"(cell volume {float(Fr(abs(C.detL), den**3)):.6f})")
    # (A) labels valid
    for r, t in enumerate(tets):
        for (i, s) in t:
            assert 0 <= i < C.n, (name, 'bad site index', r, i)
    # ---- claim 3: separation ----
    rad2 = 4 * D2  # enumerate everything within real distance 2
    mind2 = None
    minpair = None
    npairs_le2 = 0
    for i in range(C.n):
        xi = X[i]
        for (j, s) in C.ball_candidates(xi, Fr(rad2)):
            if j == i and s == (0, 0, 0):
                continue
            q = C.pt((j, s))
            dd = dot(sub(q, xi), sub(q, xi))
            if dd > rad2:
                continue
            if dd <= 2 * D2:
                npairs_le2 += 1
            if mind2 is None or dd < mind2:
                mind2, minpair = dd, (i, j, s)
    assert mind2 is not None and mind2 <= rad2
    sep_ok = mind2 > 2 * D2
    ok['3'] = sep_ok and npairs_le2 == 0
    log(f"[claim 3] min squared distance = {mind2}/{D2} = {fmt(Fr(mind2, D2))} "
        f"(dist {math.sqrt(mind2)/den:.9f}); pair {minpair}; margin over 2: "
        f"{Fr(mind2 - 2*D2, D2)} = {fmt(Fr(mind2-2*D2, D2))}; pairs with d^2<=2: {npairs_le2}; "
        f"zero distances: {'none' if mind2 > 0 else 'YES'} -> {'PASS' if ok['3'] else 'FAIL'}")
    # ---- claim 1 / 2 ----
    vols = 0
    maxR2 = None
    maxR2row = None
    min_margin = None
    min_margin_row = None
    nondeg = True
    empty_ok = True
    vertex_eq_ok = True
    circ = []
    for r, t in enumerate(tets):
        v = [C.pt(lab) for lab in t]
        dt = det3(sub(v[1], v[0]), sub(v[2], v[0]), sub(v[3], v[0]))
        if dt == 0:
            nondeg = False
            log(f"  row {r}: DEGENERATE")
            continue
        vols += abs(dt)
        c, R2 = circum(v)
        circ.append((c, R2))
        if maxR2 is None or R2 > maxR2:
            maxR2, maxR2row = R2, r
        labs = set(t)
        # enumerate a ball of squared radius R2 + D2 (real units: R^2 + 1) so that the
        # smallest margin found is the global one whenever it is < 1 (real units)
        cands = C.ball_candidates(c, R2 + D2)
        found_vertices = set()
        for lab in cands:
            q = C.pt(lab)
            pw = sum((q[k] - c[k]) ** 2 for k in range(3)) - R2
            if lab in labs:
                found_vertices.add(lab)
                if pw != 0:
                    vertex_eq_ok = False
                continue
            if pw <= 0:
                empty_ok = False
                log(f"  row {r}: point {lab} in CLOSED circumball, power {pw}")
            if min_margin is None or pw < min_margin:
                min_margin, min_margin_row = pw, (r, lab)
        if found_vertices != labs:
            vertex_eq_ok = False
            log(f"  row {r}: enumeration did not find all vertices (positive-control failure)")
    vol_ok = (vols == 6 * abs(C.detL))
    # (D) distinct mod lattice
    cf = [canon(t) for t in tets]
    distinct_ok = len(set(cf)) == len(cf)
    # (F) every site a vertex
    used = {i for t in tets for (i, s) in t}
    allsites_ok = used == set(range(C.n))
    assert min_margin is not None and min_margin < D2
    ok['1'] = nondeg and empty_ok and vertex_eq_ok and vol_ok and distinct_ok and allsites_ok
    log(f"[claim 1] nondegenerate: {nondeg}; rows distinct mod L: {distinct_ok}; "
        f"every site is a vertex: {allsites_ok}; enumeration found all 4 vertices on the sphere "
        f"(positive control): {vertex_eq_ok}")
    log(f"          sum|det| = {vols}, 6|det L| = {6*abs(C.detL)} -> volume match {vol_ok}")
    log(f"          strict empty closed circumballs: {empty_ok}; smallest margin |q-c|^2-R^2 = "
        f"{Fr(min_margin, 1) / D2} = {fmt(Fr(min_margin) / D2, 12)} (row {min_margin_row[0]}, point {min_margin_row[1]})"
        f" -> {'PASS' if ok['1'] else 'FAIL'}")
    ok['2'] = maxR2 < D2
    log(f"[claim 2] max squared circumradius = {maxR2 / D2} = {fmt(maxR2 / D2, 12)} (row {maxR2row}); "
        f"R = {math.sqrt(float(maxR2/D2)):.9f} -> {'PASS' if ok['2'] else 'FAIL'}")
    # ---- degrees ----
    # index rows by (site_k, site_l, shift_l - shift_k)
    idx = defaultdict(list)
    for r, t in enumerate(tets):
        for k in range(4):
            for l in range(4):
                if k != l:
                    (ik, sk), (il, sl) = t[k], t[l]
                    idx[(ik, il, sub(sl, sk))].append((r, k, l, sk))

    def degree(a, b):
        (ia, sa), (ib, sb) = a, b
        hits = idx.get((ia, ib, sub(sb, sa)), [])
        tetset = set()
        for (r, k, l, sk) in hits:
            u = sub(sa, sk)
            tetset.add((r, u))
        assert len(tetset) == len(hits)
        return len(tetset), sorted(tetset)

    # edge classes and their degrees; check sum of degrees = 6 * #rows
    edge_classes = {}
    for r, t in enumerate(tets):
        for k, l in itertools.combinations(range(4), 2):
            a, b = t[k], t[l]
            key = min(canon_edge(a, b), canon_edge(b, a))
            if key not in edge_classes:
                edge_classes[key] = degree(a, b)[0]
    degsum = sum(edge_classes.values())
    degdist = defaultdict(int)
    for v_ in edge_classes.values():
        degdist[v_] += 1
    # face matching (cross-check, not needed by the proof): each face class in exactly 2 tets
    face_count = defaultdict(int)
    for r, t in enumerate(tets):
        for k in range(4):
            f = [t[m] for m in range(4) if m != k]
            face_count[canon(tuple(f))] += 1
    faces_ok = all(v_ == 2 for v_ in face_count.values())
    # Euler: V - E + F - T = 0 on the torus
    euler = C.n - len(edge_classes) + len(face_count) - len(tets)
    log(f"[combinatorics] edge classes {len(edge_classes)}, face classes {len(face_count)}, tets {len(tets)}; "
        f"sum of degrees {degsum} vs 6*T {6*len(tets)}; each face class in exactly 2 tets: {faces_ok}; "
        f"Euler V-E+F-T = {euler}; degree distribution {dict(sorted(degdist.items()))}")
    # dihedral-angle sums around each edge class (float diagnostic only)
    worst = 0.0
    for r, t in enumerate(tets):
        pass
    dih = defaultdict(float)
    for r, t in enumerate(tets):
        v = [tuple(float(z) / den for z in C.pt(lab)) for lab in t]
        for k, l in itertools.combinations(range(4), 2):
            m, n_ = [z for z in range(4) if z not in (k, l)]
            dih[min(canon_edge(t[k], t[l]), canon_edge(t[l], t[k]))] += dihedral(v[k], v[l], v[m], v[n_])
    for key, s in dih.items():
        worst = max(worst, abs(s - 2 * math.pi))
    log(f"[float diag] max |sum of dihedral angles around an edge - 2pi| = {worst:.3e}")
    # ---- claim 4 ----
    lo, hi = Fr(763, 1000), Fr(6, 5)
    good_rows = []
    nint = 0
    for r, t in enumerate(tets):
        v = [C.pt(lab) for lab in t]
        Ts, degs = [], []
        for k, l in itertools.combinations(range(4), 2):
            d2 = dot(sub(v[k], v[l]), sub(v[k], v[l]))
            Ts.append(Fr(3 * d2, 8 * D2))
            degs.append(degree(t[k], t[l])[0])
        inter = all(lo < T < hi for T in Ts)
        if inter:
            nint += 1
            n5 = sum(1 for g in degs if g == 5)
            if n5 >= 5:
                good_rows.append((r, degs, Ts, n5))
    want6 = '_f6' in name
    if want6:
        ok['4'] = any(n5 == 6 for (_, _, _, n5) in good_rows)
    else:
        ok['4'] = len(good_rows) > 0
    log(f"[claim 4] intermediate rows: {nint}; intermediate rows with >=5 edges of degree 5: {len(good_rows)} "
        f"(requirement: {'all six' if want6 else 'at least five'}) -> {'PASS' if ok['4'] else 'FAIL'}")
    # counting quantities of [A5] per period (representatives = the rows)
    Ccnt = Jcnt = 0
    Ecnt = 0
    for r, t in enumerate(tets):
        v = [C.pt(lab) for lab in t]
        Ts, degs = [], []
        for k, l in itertools.combinations(range(4), 2):
            d2 = dot(sub(v[k], v[l]), sub(v[k], v[l]))
            Ts.append(Fr(3 * d2, 8 * D2))
            degs.append(degree(t[k], t[l])[0])
        Ts_sorted = sorted(Ts)
        if Ts_sorted[0] <= Fr(3, 4):
            Ccnt += 1
            if Ts_sorted[3] <= Fr(925, 1000) and Ts_sorted[5] <= Fr(110, 100):
                Jcnt += 1
        if all(lo < T < hi for T in Ts):
            Ecnt += max(sum(1 for g in degs if g == 5) - 4, 0)
    dens = Fr(C.n * den ** 3, abs(C.detL))
    log(f"[A5 counts per period] C={Ccnt}, J={Jcnt}, E={Ecnt}; criterion 2(C-J)+220J >= 55E: "
        f"{2*(Ccnt-Jcnt)+220*Jcnt >= 55*Ecnt}; density {float(dens):.6f} vs 5sqrt5/32 = {5*math.sqrt(5)/32:.6f}")
    # tetrahedra with two vertices of the same site (an edge joining a point to its own translate)
    rep = [r for r, t in enumerate(tets) if len({i for (i, s) in t}) < 4]
    # shortest lattice vector (exact enumeration over a box justified by the same bound)
    best = None
    for s in itertools.product(range(-3, 4), repeat=3):
        if s == (0, 0, 0):
            continue
        w = C.pt((0, s))
        w = sub(w, X[0])
        n2 = dot(w, w)
        if best is None or n2 < best:
            best = n2
    log(f"[extra] rows with a repeated site index: {rep if rep else 'none'}; shortest lattice vector found in "
        f"[-3,3]^3: length {math.sqrt(best)/den:.6f}")
    pairs = list(itertools.combinations(range(4), 2))
    for (r, degs, Ts, n5) in good_rows:
        log(f"   row {r} (0-based; line {r+1} of {name}.tet): labels {tets[r]}")
        log(f"     edges {pairs}")
        log(f"     degrees {degs} ({n5} of degree 5)")
        log(f"     T = {[str(T) for T in Ts]}")
        log(f"       ~ {[round(float(T), 6) for T in Ts]}; min T - .763 = {fmt(min(Ts)-lo, 6)}, 1.2 - max T = {fmt(hi-max(Ts), 6)}")
    # extra: min T over all edges (the 'no edge has T <= .75' remark)
    minT = None
    for r, t in enumerate(tets):
        v = [C.pt(lab) for lab in t]
        for k, l in itertools.combinations(range(4), 2):
            d2 = dot(sub(v[k], v[l]), sub(v[k], v[l]))
            T = Fr(3 * d2, 8 * D2)
            if minT is None or T < minT:
                minT = T
    log(f"[extra] min T over all Delaunay edges = {minT} ~ {float(minT):.6f} (> 3/4: {minT > Fr(3,4)}); "
        f"min T over all pairs = 3*mind2/8 = {Fr(3*mind2, 8*D2)} ~ {float(Fr(3*mind2, 8*D2)):.6f}")
    # extra: does the point set have a finer period lattice (x_j - x_0 a period)?
    sites_set = set()
    for j in range(C.n):
        sites_set.add(reduce_mod_L(C, X[j]))
    finer = []
    for j in range(1, C.n):
        tvec = sub(X[j], X[0])
        if all(reduce_mod_L(C, add(X[i], tvec)) in sites_set for i in range(C.n)):
            finer.append(j)
    log(f"[extra] sites j with x_j - x_0 a period of P (finer period lattice): {finer if finer else 'none'}")
    log(f"SUMMARY {name}: " + ", ".join(f"claim {k}: {'PASS' if ok[k] else 'FAIL'}" for k in '1234'))
    return ok


def reduce_mod_L(C, x):
    """Exact reduction of an integer-unit point modulo L to fractional coords in [0,1)^3."""
    s = [sum(C.Linv[k][t] * x[t] for t in range(3)) for k in range(3)]
    return tuple(z - math.floor(z) for z in s)


def canon_edge(a, b):
    (ia, sa), (ib, sb) = a, b
    return (ia, ib, sub(sb, sa))


def dihedral(a, b, c, d):
    """Interior dihedral angle along edge ab of tetrahedron abcd (floats)."""
    def s(u, v):
        return (u[0] - v[0], u[1] - v[1], u[2] - v[2])
    def cr(u, v):
        return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
    e = s(b, a)
    n1 = cr(e, s(c, a))
    n2 = cr(e, s(d, a))
    cs = (n1[0] * n2[0] + n1[1] * n2[1] + n1[2] * n2[2]) / (math.sqrt(dot(n1, n1)) * math.sqrt(dot(n2, n2)))
    return math.acos(max(-1.0, min(1.0, cs)))


if __name__ == '__main__':
    d = sys.argv[1]
    outs = {}
    def log(s):
        print(s, flush=True)
    for name in sys.argv[2:]:
        try:
            outs[name] = check(d, name, log)
        except Exception as ex:  # any failed assertion is a rejection
            log(f"ERROR in {name}: {type(ex).__name__}: {ex} -> certificate REJECTED")
            outs[name] = {c: False for c in '1234'}
    print('FINAL:', {k: ''.join('P' if v[c] else 'F' for c in '1234') for k, v in outs.items()})
