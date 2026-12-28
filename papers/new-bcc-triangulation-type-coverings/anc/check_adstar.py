"""Exact checks for the Delaunay simplices of the lattice A_d^*, d = 2, ..., 6.

Normalisation: a superbase v_0, ..., v_d with |v_i|^2 = d and v_i.v_j = -1 for
i != j, so v_0 + ... + v_d = 0. It is realised by b_i / sqrt(d+1), where
b_i = (d+1) e_i - (1, ..., 1) in Z^(d+1), whose Gram matrix is d+1 times that
of the v_i. A point x = n_0 v_0 + ... + n_d v_d has integer coefficients n_i,
defined up to adding the same integer to all of them, and |x|^2 = n^T G n with
G the Gram matrix of the v_i. All arithmetic is with integers and fractions.

For each permutation pi of {0, ..., d} let T_pi be the simplex with vertices
w_0 = 0 and w_k = v_pi(0) + ... + v_pi(k-1), k = 1, ..., d. Checked for each d:
 1. The Gram matrix of the b_i is (d+1) G. The squared covolume, the
    determinant of the Gram matrix of v_1, ..., v_d, is (d+1)^(d-1).
 2. w_j.w_k = j (d+1-k) for j <= k, with G and with the explicit vectors.
 3. The centroid g of each T_pi satisfies 2 g.w_k = |w_k|^2 for all k, so it is
    the circumcentre. The squared circumradius is R^2 = d(d+2)/12 and the sum
    of the squared edge lengths is (d+1)^2 R^2.
 4. The average over all (d+1)! permutations of the matrix
    sum_{j<k} (w_j - w_k)(w_j - w_k)^T is ((d+1)^2 R^2 / d) times the identity
    on the hyperplane: its bilinear value on (v_i, v_j) is
    ((d+1)^2 R^2 / d) v_i.v_j for all i, j.
 5. The (d+1)! simplices are distinct. T_rot = T_pi - w_k when rot is the
    cyclic rotation (pi(k), ..., pi(d), pi(0), ..., pi(k-1)), and two simplices
    are lattice translates of each other exactly when their permutations
    differ by a cyclic rotation, so there are d! translation classes. The
    coefficient matrix of w_1, ..., w_d in the basis v_1, ..., v_d has
    determinant +-1, so every simplex has volume covolume/d!. Every facet
    through 0 lies in exactly two of the simplices at 0. The vertices other
    than 0 of the simplices at 0 are the 2^(d+1) - 2 distinct points
    sum_{i in I} v_i, I a nonempty proper subset of {0, ..., d}.
 6. |x - g|^2 - R^2 = sum over i before j in the order pi of d_ij (d_ij - 1),
    d_ij = n_i - n_j, as an identity of polynomials in n_0, ..., n_d, so for
    every lattice point. It is also evaluated directly on a box. Hence the
    power is an even integer >= 0. A pair with |n_i - n_j| >= 2 contributes at
    least 2, so the zero set and the value 2 are decided by the points whose
    coefficients can be taken in {0, 1}: the power is 0 exactly at the d+1
    vertices and its smallest positive value is 2. So the nearest non-vertex
    lattice points are at squared distance R^2 + 2 from the centre, and
    (that distance / R)^2 = 1 + 24/(d(d+2)).
 7. Scaled to circumradius 1 (the covering radius, since the simplices form a
    triangulation with empty circumspheres) the covolume V_d satisfies
    V_d^2 = (d+1)^(d-1) (12/(d(d+2)))^d, equivalently
    1/V_d^2 = (d+1) (d(d+2)/(12(d+1)))^d. This gives V_2 = 3 sqrt3/2,
    V_3 = 32/(5 sqrt5) (V_3^2 = 1024/125), V_4 = 5 sqrt5/4, and with kappa_2 = pi,
    kappa_4 = pi^2/2 the densities kappa_d/V_d = 2 pi/(3 sqrt3) and
    2 pi^2/(5 sqrt5) for d = 2, 4.

Controls (planted false statements that the same checks must reject): for a
Gram matrix with one conorm 2 and the others 1 the centroid is not the
circumcentre, for a superbase with one positive inner product the
circumsphere of some T_pi contains a lattice point, a wrong constant for R^2,
and the exponent d in place of d-1 in the formula for V_d^2.

Run: python3 -I -B anc/check_adstar.py   (or python3 -I -B check_adstar.py inside anc/)
Standard library only. The box used for each d is printed.
"""
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import factorial

if not __debug__:
    raise SystemExit("Run without -O or -OO. All assertions must be active.")

NAME = "check_adstar.py"
CHECKS = 0
CONTROLS = 0
DIMENSIONS = range(2, 7)
BOX = {2: 4, 3: 3, 4: 2, 5: 2, 6: 1}   # coefficients taken with minimum 0 and maximum <= BOX[d]


def ok(what, cond):
    global CHECKS
    if cond is not True:
        raise AssertionError("check failed: " + what)
    CHECKS += 1
    print("ok  " + what)


def detected(what, cond):
    """cond is the verdict of a check on a planted false statement."""
    global CONTROLS
    if cond is not False:
        raise AssertionError("control not detected: " + what)
    CONTROLS += 1
    print("ok  control detected: " + what)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def matvec(m, x):
    return [dot(row, x) for row in m]


def ip(G, x, y):
    return dot(x, matvec(G, y))


def det(m):
    """Exact determinant by fraction-free Gaussian elimination (Bareiss)."""
    a = [list(r) for r in m]
    n = len(a)
    sign, prev = 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1]


def gram_from_conorms(lam):
    n = len(lam)
    return [[sum(lam[i][m] for m in range(n) if m != i) if i == j else -lam[i][j]
             for j in range(n)] for i in range(n)]


def principal(d):
    n = d + 1
    lam = [[0 if i == j else 1 for j in range(n)] for i in range(n)]
    return lam, gram_from_conorms(lam)


def vertices(pi):
    n = len(pi)
    out = []
    for k in range(n):
        w = [0] * n
        for a in range(k):
            w[pi[a]] = 1
        out.append(tuple(w))
    return out


def normal(x):
    m = min(x)
    return tuple(a - m for a in x)


def rotate(pi, k):
    return pi[k:] + pi[:k]


def centroid_is_circumcentre(G, pi):
    """2 g.w_k = |w_k|^2 for all k, with g the centroid (n g = S)."""
    w = vertices(pi)
    n = len(pi)
    S = [sum(col) for col in zip(*w)]
    return all(2 * ip(G, S, wk) == n * ip(G, wk, wk) for wk in w)


def circumradius_sq_is(G, pi, r2):
    """|w_k - g|^2 = r2 for all k, with g the centroid."""
    w = vertices(pi)
    n = len(pi)
    S = [sum(col) for col in zip(*w)]
    return all(Fr(ip(G, [n * a - b for a, b in zip(wk, S)],
                     [n * a - b for a, b in zip(wk, S)]), n * n) == r2 for wk in w)


def circumsphere_empty(G, lam, pi, pts):
    """The power |x|^2 - l_pi(x) of every point is >= 0, where l_pi(x) =
    sum_{i before j} lam_ij (n_i - n_j) is the linear function that equals
    |x|^2 at the vertices, so that |x|^2 - l_pi(x) = |x - c|^2 - |c|^2 for the
    circumcentre c."""
    n = len(pi)
    for x in pts:
        lpi = sum(lam[pi[a]][pi[b]] * (x[pi[a]] - x[pi[b]])
                  for a in range(n) for b in range(a + 1, n))
        if ip(G, x, x) - lpi < 0:
            return False
    return True


def vd_squared_formula(d, covol2, r2, exponent):
    return Fr(covol2) / r2 ** d == (d + 1) ** exponent * Fr(12, d * (d + 2)) ** d


def box_points(n, k):
    return [x for x in product(range(k + 1), repeat=n) if min(x) == 0]


for d in DIMENSIONS:
    n = d + 1
    lam, G = principal(d)
    R2 = Fr(d * (d + 2), 12)
    perms = list(permutations(range(n)))
    print("--- d = %d: %d permutations" % (d, len(perms)))

    # 1. explicit superbase and covolume
    b = [tuple((n if m == i else 0) - 1 for m in range(n)) for i in range(n)]
    ok("d=%d: Gram matrix of b_i = (d+1) e_i - (1,...,1) is (d+1) G" % d,
       all(dot(b[i], b[j]) == n * G[i][j] for i in range(n) for j in range(n)))
    covol2 = det([row[1:] for row in G[1:]])
    ok("d=%d: squared covolume det Gram(v_1..v_d) = (d+1)^(d-1) = %d" % (d, n ** (d - 1)),
       covol2 == n ** (d - 1))

    inner_ok = explicit_ok = centre_ok = radius_ok = edges_ok = True
    poly_ok = vol_ok = True
    frame = [[0] * n for _ in range(n)]
    simplices, classes, facets = set(), {}, {}
    for pi in perms:
        w = vertices(pi)
        Gw = [matvec(G, wk) for wk in w]
        inner_ok &= all(dot(w[j], Gw[k]) == j * (n - k)
                        for j in range(n) for k in range(j, n))
        ex = [tuple(sum(wk[i] * b[i][m] for i in range(n)) for m in range(n)) for wk in w]
        explicit_ok &= all(dot(ex[j], ex[k]) == n * j * (n - k)
                           for j in range(n) for k in range(j, n))
        centre_ok &= centroid_is_circumcentre(G, pi)
        radius_ok &= circumradius_sq_is(G, pi, R2)
        esum = 0
        for j in range(n):
            for k in range(j + 1, n):
                e = [a - c for a, c in zip(w[j], w[k])]
                Ge = matvec(G, e)
                esum += dot(e, Ge)
                for i in range(n):
                    for m in range(n):
                        frame[i][m] += Ge[i] * Ge[m]
        edges_ok &= esum == n * n * R2

        # 6. polynomial identity: compare quadratic, linear and constant parts
        S = [sum(col) for col in zip(*w)]
        GS = matvec(G, S)
        lin_left = [Fr(-2 * a, n) for a in GS]
        const_left = Fr(dot(S, GS), n * n) - R2
        quad_right = [[0] * n for _ in range(n)]
        lin_right = [0] * n
        for a in range(n):
            for c in range(a + 1, n):
                i, j = pi[a], pi[c]
                quad_right[i][i] += 1
                quad_right[j][j] += 1
                quad_right[i][j] -= 1
                quad_right[j][i] -= 1
                lin_right[i] -= 1
                lin_right[j] += 1
        poly_ok &= (quad_right == G and lin_left == lin_right and const_left == 0)

        # 5. volume, distinctness, classes, facets
        coeff = [[wk[i] - wk[0] for i in range(1, n)] for wk in w[1:]]
        vol_ok &= abs(det(coeff)) == 1
        key = frozenset(normal(wk) for wk in w)
        simplices.add(key)
        cls = min(tuple(sorted(normal([a - c for a, c in zip(wj, wk)]) for wj in w)) for wk in w)
        classes.setdefault(cls, []).append(pi)
        for j in range(1, n):
            f = frozenset(normal(wk) for m, wk in enumerate(w) if m != j)
            facets[f] = facets.get(f, 0) + 1

    ok("d=%d: w_j.w_k = j(d+1-k) for j <= k, all permutations" % d, inner_ok)
    ok("d=%d: the explicit vectors in Z^(d+1) give (d+1) j(d+1-k)" % d, explicit_ok)
    ok("d=%d: centroid = circumcentre (2 g.w_k = |w_k|^2) for every simplex" % d, centre_ok)
    ok("d=%d: R^2 = d(d+2)/12 = %s for every simplex" % (d, R2), radius_ok)
    ok("d=%d: sum of squared edge lengths = (d+1)^2 R^2 = %s for every simplex"
       % (d, n * n * R2), edges_ok)
    scalar = n * n * R2 / d
    ok("d=%d: averaged edge matrix has bilinear value ((d+1)^2 R^2/d) v_i.v_j = "
       "(%s) v_i.v_j on all pairs (v_i, v_j)" % (d, scalar),
       all(Fr(frame[i][m], len(perms)) == scalar * G[i][m]
           for i in range(n) for m in range(n)))
    ok("d=%d: |x - g|^2 - R^2 = sum_{i before j} d_ij (d_ij - 1) as polynomials, "
       "all permutations" % d, poly_ok)
    ok("d=%d: the %d simplices are pairwise distinct" % (d, len(perms)),
       len(simplices) == len(perms))
    rot_ok = True
    for pi in perms:
        w = vertices(pi)
        for k in range(n):
            shifted = {normal([a - c for a, c in zip(wj, w[k])]) for wj in w}
            rot_ok &= shifted == {normal(v) for v in vertices(rotate(pi, k))}
    ok("d=%d: T_rot = T_pi - w_k for all cyclic rotations" % d, rot_ok)
    ok("d=%d: %d translation classes, each consisting of the d+1 cyclic rotations "
       "of one permutation" % (d, factorial(d)),
       len(classes) == factorial(d)
       and all(sorted(members) == sorted(rotate(members[0], k) for k in range(n))
               for members in classes.values()))
    ok("d=%d: coefficient matrices have determinant +-1, so each simplex has "
       "volume covolume/d!" % d, vol_ok)
    ok("d=%d: each of the %d facets through 0 lies in exactly two simplices at 0"
       % (d, len(facets)), all(c == 2 for c in facets.values()))
    edges0 = {normal(wk) for pi in perms for wk in vertices(pi)[1:]}
    subsets = {tuple(1 if i in I else 0 for i in range(n))
               for r in range(1, n) for I in combinations(range(n), r)}
    ok("d=%d: the vertices other than 0 of the simplices at 0 are the %d distinct points "
       "sum_{i in I} v_i, I a nonempty proper subset" % (d, 2 ** n - 2),
       edges0 == subsets and len(subsets) == 2 ** n - 2)

    # 6. the box
    K = BOX[d]
    pts = box_points(n, K)
    box_ok = True
    min_pos = None
    zero_sets_ok = True
    for pi in perms:
        w = vertices(pi)
        S = [sum(col) for col in zip(*w)]
        GS = matvec(G, S)
        verts = {normal(wk) for wk in w}
        zeros = set()
        for x in pts:
            left_n = n * ip(G, x, x) - 2 * dot(GS, x)       # n (|x - g|^2 - R^2)
            right = 0
            for a in range(n):
                for c in range(a + 1, n):
                    dd = x[pi[a]] - x[pi[c]]
                    right += dd * (dd - 1)
            box_ok &= left_n == n * right and right >= 0
            if right == 0:
                zeros.add(x)
            elif min_pos is None or right < min_pos:
                min_pos = right
        zero_sets_ok &= zeros == verts
        box_ok &= circumsphere_empty(G, lam, pi, pts)
    ok("d=%d: box of the %d lattice points whose coefficients, taken with minimum 0, "
       "are at most %d: for every permutation the power equals the sum and is >= 0"
       % (d, len(pts), K), box_ok)
    ok("d=%d: in the box the power vanishes exactly at the d+1 vertices "
       "(the box contains all points with coefficients in {0, 1})" % d,
       zero_sets_ok and K >= 1)
    ok("d=%d: smallest positive power 2, so (nearest non-vertex distance / R)^2 = "
       "1 + 24/(d(d+2)) = %s" % (d, (R2 + 2) / R2),
       min_pos == 2 and (R2 + 2) / R2 == 1 + Fr(24, d * (d + 2)))
    ok("d=%d: V_d^2 = (d+1)^(d-1) (12/(d(d+2)))^d = %s" % (d, Fr(covol2) / R2 ** d),
       vd_squared_formula(d, covol2, R2, d - 1))
    ok("d=%d: equivalently 1/V_d^2 = (d+1) (d(d+2)/(12(d+1)))^d" % d,
       R2 ** d / covol2 == n * Fr(d * (d + 2), 12 * n) ** d)
    if d == 2:
        ok("d=2: V_2^2 = 27/4 = (3 sqrt3/2)^2, so kappa_2/V_2 = pi/V_2 = 2 pi/(3 sqrt3)",
           Fr(covol2) / R2 ** 2 == Fr(27, 4) == Fr(3, 2) ** 2 * 3 and 1 / Fr(3, 2) == Fr(2, 3))
    if d == 3:
        ok("d=3: V_3^2 = 1024/125 = (32/(5 sqrt5))^2 (32^2 = 1024, (5 sqrt5)^2 = 125)",
           Fr(covol2) / R2 ** 3 == Fr(1024, 125) and 32 ** 2 == 1024 and 5 ** 2 * 5 == 125)
    if d == 4:
        ok("d=4: V_4^2 = 125/16 = (5 sqrt5/4)^2, so kappa_4/V_4 = (pi^2/2)/V_4 = 2 pi^2/(5 sqrt5)",
           Fr(covol2) / R2 ** 4 == Fr(125, 16) == Fr(5, 4) ** 2 * 5
           and Fr(1, 2) / Fr(5, 4) == Fr(2, 5))

    # controls
    lam_bad = [row[:] for row in lam]
    lam_bad[0][1] = lam_bad[1][0] = 2
    detected("d=%d: with conorm lambda_01 = 2 (others 1) the centroid of T_id is "
             "the circumcentre" % d,
             centroid_is_circumcentre(gram_from_conorms(lam_bad), tuple(range(n))))
    lam_pos = [[0 if i == j else 4 for j in range(n)] for i in range(n)]
    lam_pos[0][1] = lam_pos[1][0] = -1
    G_pos = gram_from_conorms(lam_pos)
    pd = all(det([row[1:m + 1] for row in G_pos[1:m + 1]]) > 0 for m in range(1, n))
    ok("d=%d: the superbase with v_0.v_1 = 1 and v_i.v_j = -4 otherwise is a "
       "positive definite lattice (leading minors > 0)" % d, pd)
    detected("d=%d: for that superbase the circumsphere of T_id is empty "
             "(x = v_1 has power -2)" % d,
             circumsphere_empty(G_pos, lam_pos, tuple(range(n)), pts))
    detected("d=%d: R^2 = d(d+1)/12" % d,
             circumradius_sq_is(G, tuple(range(n)), Fr(d * (d + 1), 12)))
    detected("d=%d: V_d^2 = (d+1)^d (12/(d(d+2)))^d" % d,
             vd_squared_formula(d, covol2, R2, d))

print("%s: all %d checks passed, %d controls detected" % (NAME, CHECKS, CONTROLS))
