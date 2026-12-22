#!/usr/bin/env python3
"""Verification script for the note "The discrete monotonicity property fails from rank four".
Standard library only, exact integer / rational arithmetic. Run: python3 verify.py   (a few seconds on one thread)

Checks, each with an assertion:
 (1) the explicit simplex K in R^4 of Proposition 4.1: the printed vertices, the order-five symmetry, 125 lattice points
     in the 4096-point box, 15 classes mod 2, 76 classes mod 3, the missed classes, with a box control for the residue counter,
     and the construction described after it (the lattice points of C and of the relative interior of 2C).
 (2) the cyclic family S_{d,r} of Theorem 1.1 for 1 <= d <= 5, r = 2, 3, 4 and (d, r) = (6, 2): the integer inequalities agree
     with the lexicographic rule on every composition, exactly one class is missed mod r and exactly d + 1 mod r + 1. Also the
     counts and fractions of Example 3.2 and Corollary 5.1(b).
 (3) the successive-minima moduli q_1 = ... = q_4 = 6 of K, Remark 5.3 (so the Betke-Henk-Wills bound for K is 1296 >= 125).
 (4) the arithmetic of the 0-symmetric bodies of Corollary 5.2 for d = 4 (rank-4 subgroup in R^5) and d = 6 (full lattice
     in R^7), from the residue sets of P and -P (the middle section contains {-1,0,1}^d, so it meets every class).
"""
import math
from itertools import product
from fractions import Fraction as F

def classes(points, q):
    return {tuple(x % q for x in p) for p in points}

# ---------------------------------------------------------------- (1) the explicit simplex K
ROWS = [(58, -5, -7, -8, -9), (-14, 9, 4, 2, 1), (-6, -1, 8, 3, 1), (2, -1, -2, 7, 2), (18, -2, -3, -4, 5)]
def in_K(x):
    return all(c + sum(a * b for a, b in zip(co, x)) >= 1 for c, *co in ROWS)

def check_K():
    # the five linear parts sum to zero and the constants minus 1 sum to 53, so every slack is at most 53 on K
    assert all(sum(r[k] for r in ROWS) == 0 for k in range(1, 5)) and sum(r[0] - 1 for r in ROWS) == 53
    # bounding box from the exact vertices (solve four equalities)
    def solve(M, rhs):
        n = len(M)
        A = [[F(v) for v in row] + [F(b)] for row, b in zip(M, rhs)]
        for i in range(n):
            p = next(r for r in range(i, n) if A[r][i] != 0)
            A[i], A[p] = A[p], A[i]
            A[i] = [v / A[i][i] for v in A[i]]
            for r in range(n):
                if r != i and A[r][i] != 0: A[r] = [v - A[r][i] * w for v, w in zip(A[r], A[i])]
        return [A[i][n] for i in range(n)]
    verts = []
    for omit in range(5):
        rows = [r for k, r in enumerate(ROWS) if k != omit]
        v = solve([list(r[1:]) for r in rows], [1 - r[0] for r in rows])
        assert ROWS[omit][0] + sum(a * b for a, b in zip(ROWS[omit][1:], v)) == 54   # slack 53 at the opposite vertex
        verts.append(v)
    lo = [min(v[k] for v in verts) for k in range(4)]
    hi = [max(v[k] for v in verts) for k in range(4)]
    assert all(-2 < l and h < 7 for l, h in zip(lo, hi))
    # the printed vertices: cyclic shifts, in y = (x, 8 - sum x), of (429, 323, 270, -578, 2284)/341
    y0 = [F(t, 341) for t in (429, 323, 270, -578, 2284)]
    V = {tuple(v) for v in verts}
    assert {tuple(y0[(i + k) % 5] for i in range(4)) for k in range(5)} == V
    # x -> (8 - x1 - x2 - x3 - x4, x1, x2, x3) permutes the vertices and has order five (so it is unimodular)
    phi = lambda x: (8 - sum(x), x[0], x[1], x[2])
    assert {phi(v) for v in V} == V
    for v in V:
        w = v
        for _ in range(5):
            w = phi(w)
        assert w == v and phi(v) != v
    box = list(product(range(-1, 7), repeat=4))      # the 4096 points of {-1,...,6}^4
    assert len(box) == 4096
    A = [x for x in box if in_K(x)]
    assert {phi(x) for x in A} == set(A)
    assert len(A) == 125
    c2, c3 = classes(A, 2), classes(A, 3)
    assert len(c2) == 15 and set(product(range(2), repeat=4)) - c2 == {(0, 0, 0, 0)}
    miss3 = set(product(range(3), repeat=4)) - c3
    assert len(c3) == 76 and miss3 == {(2, 2, 2, 2), (0, 2, 2, 2), (2, 0, 2, 2), (2, 2, 0, 2), (2, 2, 2, 0)}
    assert [len(classes(A, q)) for q in (4, 5)] == [110, 125]
    assert 76 * 16 - 15 * 81 == 1
    # control: a box, where N_q = prod min(q, side)
    box = list(product(range(-1, 3), range(5, 7), range(-2, 3), range(-4, 2)))
    assert (len(box), len(classes(box, 2)), len(classes(box, 3))) == (240, 16, 54)
    # cyclic form: in y = (x, 8 - sum x) the inequalities are the cyclic shifts of (9,4,2,1,0).y >= 15
    w = (9, 4, 2, 1, 0)
    for x in product(range(-2, 8), repeat=4):
        y = x + (8 - sum(x),)
        assert in_K(x) == all(sum(w[j] * y[(i + j) % 5] for j in range(5)) >= 15 for i in range(5))
    # the construction after Proposition 4.1: C = {y_1 + ... + y_5 = 4, f_i(y) >= 7}
    # with f_i(y) = 9y_i + 4y_{i+1} + 2y_{i+2} + y_{i+3}
    def f(y, i):
        return sum(w[j] * y[(i + j) % 5] for j in range(5))
    def lattice_points(total, thr):
        # the exact vertices of {sum y = total, f_i(y) >= thr} give a box that contains all its lattice points
        vs = []
        for omit in range(5):
            M = [[w[(j - i) % 5] for j in range(5)] for i in range(5) if i != omit] + [[1] * 5]
            vs.append(solve(M, [thr] * 4 + [total]))
        rng = range(math.floor(min(min(v) for v in vs)), math.ceil(max(max(v) for v in vs)) + 1)
        ys = [x + (total - sum(x),) for x in product(rng, repeat=4)]
        return [y for y in ys if all(f(y, i) >= thr for i in range(5))]
    C = lattice_points(4, 7)
    assert set(C) == {tuple((0, 1, 1, 1, 1)[(j - k) % 5] for j in range(5)) for k in range(5)}
    assert all(sum(f(y, i) == 7 for i in range(5)) == 1 for y in C)          # each point on exactly one facet
    assert sorted(i for y in C for i in range(5) if f(y, i) == 7) == [0, 1, 2, 3, 4]    # and one point on each facet
    t2 = 2 * 7
    C2 = lattice_points(2 * 4, t2)                                            # the doubled simplex 2C
    assert (0, 2, 2, 2, 2) in C2                                              # control: 2C itself is not K
    assert {y[:4] for y in C2 if all(f(y, i) > t2 for i in range(5))} == set(A)
    print("(1) K: 125 lattice points, N_2 = 15/16, N_3 = 76/81, N_4 = 110, N_5 = 125, 76/81 - 15/16 = 1/1296   OK")
    print("    C: lattice points = the five rotations of (0,1,1,1,1), K cap Z^4 = the lattice points of relint(2C)   OK")
    return A

# ---------------------------------------------------------------- (2) the cyclic family
def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for a in range(total + 1):
        for t in compositions(total - a, parts - 1):
            yield (a,) + t

def family(d, r):
    """lattice points of S_{d,r} as tuples (y_1..y_d), checking the lexicographic description on every composition"""
    n, B = d + 1, r * d + 2
    w = [B ** (d - j) for j in range(n)]
    T = 1 + r * sum(B ** j for j in range(d))
    pts = []
    for y in compositions(r * d, n):
        rot = [y[i:] + y[:i] for i in range(n)]
        by_ineq = all(sum(a * b for a, b in zip(w, t)) >= T for t in rot)
        by_lex = all(t > (0,) + (r,) * d for t in rot)
        assert by_ineq == by_lex
        if by_ineq: pts.append(y[:d])
    return pts

def check_family():
    out = {}
    for d, r in [(d, r) for d in range(1, 6) for r in (2, 3, 4)] + [(6, 2)]:
        P = family(d, r)
        s = r + 1
        miss_r = set(product(range(r), repeat=d)) - classes(P, r)
        miss_s = set(product(range(s), repeat=d)) - classes(P, s)
        assert miss_r == {(0,) * d}
        assert miss_s == {(r,) * d} | {tuple(0 if i == j else r for j in range(d)) for i in range(d)}
        out[(d, r)] = P
    P4, P5, P6 = out[(4, 2)], out[(5, 2)], out[(6, 2)]
    assert (len(P4), len(P5)) == (125, 561)
    assert 76 * 2 ** 4 - 15 * 3 ** 4 == 1 and 237 * 2 ** 5 - 31 * 3 ** 5 == 51 and 722 * 2 ** 6 - 63 * 3 ** 6 == 281
    # Example 3.2: d = 5 gives N_2 = 31, N_3 = 237, and 237/243 - 31/32 = 17/2592. d = 3 gives 7 and 23, the cap floor(27 * 7/8)
    assert (len(classes(P5, 2)), len(classes(P5, 3))) == (31, 237) and F(237, 243) - F(31, 32) == F(17, 2592)
    P3 = out[(3, 2)]
    assert (len(classes(P3, 2)), len(classes(P3, 3))) == (7, 23) and 23 == (27 * 7) // 8
    # Corollary 5.1(b): the ratio for S_{5,2} is 1 + 17/2511, and the product with {0,1,2} keeps the ratio
    ratio = lambda Q, d: F(len(classes(Q, 3)), 3 ** d) / F(len(classes(Q, 2)), 2 ** d)
    assert ratio(P5, 5) == 1 + F(17, 2511)
    assert ratio([p + (t,) for p in P4 for t in range(3)], 5) == ratio(P4, 4)
    print("(2) S_{d,r}: N_r = r^d - 1 and N_{r+1} = (r+1)^d - (d+1) for d <= 5, r = 2,3,4 and (d,r) = (6,2)   OK")
    return out

# ---------------------------------------------------------------- (3) moduli of K
def check_moduli():
    L = [r[1:] for r in ROWS]
    # x in K - K  <=>  sum_j |l_j.x| <= 106 (two slack vectors, each nonnegative with sum 53, differ by x).
    # So 2/lambda_i is 106 divided by the i-th successive minimum of the norm |v| = sum_j |l_j.v| on Z^4.
    best = {}
    for v in product(range(-9, 10), repeat=4):
        if any(v):
            nv = sum(abs(sum(a * b for a, b in zip(l, v))) for l in L)
            best.setdefault(nv, []).append(v)
    m = min(best)
    assert m == 18
    # completeness of the box |v_i| <= 9: the five values w_j = l_j.v sum to zero, so norm <= 18 forces |w_j| <= 9,
    # with v = C w (C the inverse of the 4x4 matrix l_1..l_4) this gives |v_i| <= 9 * sum_j |c_ij|, checked to be <= 9.
    def solve_inv():
        M = [[F(x) for x in L[j]] for j in range(4)]
        inv = []
        for k in range(4):
            A = [row[:] + [F(1 if i == k else 0)] for i, row in enumerate(M)]
            for i in range(4):
                p = next(r for r in range(i, 4) if A[r][i] != 0)
                A[i], A[p] = A[p], A[i]
                A[i] = [x / A[i][i] for x in A[i]]
                for r_ in range(4):
                    if r_ != i and A[r_][i] != 0: A[r_] = [x - A[r_][i] * y for x, y in zip(A[r_], A[i])]
            inv.append([A[i][4] for i in range(4)])
        return [[inv[k][i] for k in range(4)] for i in range(4)]     # v = C w, w = (l_1.v .. l_4.v)
    C = solve_inv()
    # norm <= 18 implies |w_j| <= 9, hence |v_i| <= 9 * sum_j |c_ij|
    bound = max(9 * sum(abs(c) for c in row) for row in C)
    assert bound <= 9, bound
    short = [v for v in best[18]]
    # four linearly independent vectors of norm 18
    def rank(vs):
        M = [[F(x) for x in v] for v in vs]
        rk = 0
        for col in range(4):
            p = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
            if p is None: continue
            M[rk], M[p] = M[p], M[rk]
            for r_ in range(len(M)):
                if r_ != rk and M[r_][col] != 0:
                    f = M[r_][col] / M[rk][col]
                    M[r_] = [a - f * b for a, b in zip(M[r_], M[rk])]
            rk += 1
        return rk
    assert rank(short) == 4
    # 2/lambda_i = 106/18 = 5.88..., so q_i = floor(106/18) + 1 = 6 for i = 1..4 and the bound is 6^4 = 1296
    S = sum(r[0] - 1 for r in ROWS)                  # 53, the sum of the five slacks on K, so K - K = {|v| <= 2 * 53}
    assert 2 * S == 106 and 106 // m + 1 == 6 and 6 ** 4 == 1296 and 1296 >= 125
    print("(3) K: shortest lattice vectors of the gauge of K - K have norm 18 and span R^4, q_1 = ... = q_4 = 6, bound 1296   OK")

# ---------------------------------------------------------------- (4) symmetric bodies
def check_symmetric(fam):
    for d in (4, 6):
        P = fam[(d, 2)]
        N2, N3 = len(classes(P, 2)), len(classes(P, 3))
        assert (N2, N3) == (2 ** d - 1, 3 ** d - d - 1)
        negP = [tuple(-x for x in p) for p in P]
        assert classes(negP, 2) == classes(P, 2) and len(classes(negP, 3)) == N3
        # rank-d subgroup Z^d x {0}: the three heights -1, 0, 1 are separate cosets, and height 0 contains {-1,0,1}^d
        D2, D3 = 2 * N2 + 2 ** d, 2 * N3 + 3 ** d
        # full lattice Z^{d+1}: heights 1 and -1 coincide mod 2 and differ mod 3
        F2, F3 = N2 + 2 ** d, 2 * N3 + 3 ** d
        if d == 4:
            assert (D2, D3) == (46, 233) and D3 * 2 ** 4 - D2 * 3 ** 4 == 2          # 46/16 < 233/81
            assert F3 * 2 ** 5 - F2 * 3 ** 5 < 0                                    # no full-lattice failure from d = 4
        else:
            assert (F2, F3) == (127, 2173) and F3 * 2 ** 7 - F2 * 3 ** 7 == 395     # 127/128 < 2173/2187
    print("(4) symmetric bodies: rank-4 subgroup in R^5 (46/16 < 233/81), full lattice in R^7 (127/128 < 2173/2187)   OK")

if __name__ == "__main__":
    check_K()
    fam = check_family()
    check_moduli()
    check_symmetric(fam)
    print("all checks passed")
