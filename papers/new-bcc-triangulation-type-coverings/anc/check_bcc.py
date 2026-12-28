"""Exact checks of the facts about the body-centred cubic lattice used in the paper.

Everything is done in the unscaled lattice L = {x in Z^3 : x1 = x2 = x3 mod 2},
with integers and fractions only. The lattice of the paper is s L with
s = 2/sqrt5, so a squared length q below is s^2 q = 4q/5 in the paper's units,
where the covering radius is 1.

Checked:
 1. v0 = (1,1,1), v1 = (1,-1,-1), v2 = (-1,1,-1), v3 = (-1,-1,1) is a superbase
    of L: the four vectors add up to 0, v_i.v_j = -1 for i != j, and v1, v2, v3
    span a lattice of covolume 4, the covolume of L.
 2. For each permutation pi of {0,1,2,3} the tetrahedron T_pi with vertices
    w_0 = 0 and w_k = v_pi(0) + ... + v_pi(k-1), k = 1, 2, 3. The 24 of them
    are distinct and non-degenerate. In the family of all lattice translates
    every edge from 0 along v_i + v_j (6 edges, squared length 4) lies in 4
    tetrahedra and every edge along +-v_i (8 edges, squared length 3) in 6.
    The same holds for every edge in a box, every vertex in the box lies in 24
    tetrahedra and every triangle in exactly 2. Each tetrahedron has exactly
    two edges of valence 4, they are opposite, and its squared edge lengths
    are 3, 3, 3, 3, 4, 4.
 3. Each T_pi has squared circumradius 5/4. For x = n1 v1 + n2 v2 + n3 v3
    (n0 = 0) the power |x - c|^2 - 5/4 equals sum over i before j in the order
    pi of d_ij (d_ij - 1), d_ij = n_i - n_j. This is checked as an identity of
    polynomials in n (so for every lattice point) and by direct evaluation in
    coordinates on a box. Hence the power is an even integer >= 0, it is 0
    exactly at the four vertices, and its smallest positive value is 2: every
    other lattice point is at squared distance >= 13/4 from the circumcentre.
 4. The squared norms of the nonzero lattice vectors begin 3, 4, 8, 11, 12, and
    no squared norm lies strictly between 4 and 8.
 5. Let G be the graph on L joining points at squared distance 3 or 4. The
    cliques of G through 0 number 1, 14, 36, 24 for sizes 1, 2, 3, 4, there is
    no clique of size 5, and the 4-cliques are exactly the 24 tetrahedra T_pi.
    The common neighbours of 0 and (2,0,0) are the four points (1, +-1, +-1),
    two of them are adjacent exactly when they differ in one sign, and the
    four resulting 4-cliques are tetrahedra of the triangulation.
 6. The tetrahedron 0, (1,1,1), (2,0,0), (1,1,-1) (T_pi for pi = (0,1,2,3)) has
    circumcentre z = (1, 1/2, 0). The lattice points at squared distance at
    most 5 from z (scaled: distance at most 2) are exactly 8: the four
    vertices at 5/4 and four points at 13/4. The next squared distance is
    21/4 > 5. With V = 32/(5 sqrt5), (4 pi/3) 2^3/V = (5/3) sqrt5 pi lies
    strictly between 11.708 and 11.709, in particular above 8. Here pi is
    enclosed by rationals from Machin's formula pi = 16 atan(1/5) - 4 atan(1/239),
    checked through (5 + i)^4 (239 - i) = 114244 (1 + i), and alternating
    series.
 7. With b = sqrt(8/5) - 1 (paper's units): 2 sqrt(8/5) - 2b = 2,
    sqrt10 b = 4 - sqrt10 < 1, 4b < sqrt(12/5), 2b < s sqrt3. Numbers of the
    form p + q sqrt10 (p, q rational) are handled exactly, and every
    comparison is reduced to a comparison of rationals by squaring, with the
    squaring steps written out below.

Controls (planted false statements that the same checks must reject): at
displacement b + 1/1000 two points at unscaled squared distance 8 can be
closer than 2, the graph with squared distances 3, 4 and 8 has larger cliques,
the tetrahedron 0, (2,0,0), (0,2,0), (1,1,1) has a lattice point inside
its circumsphere, and (5/3) sqrt5 pi is not between 11.709 and 11.710.

Run: python3 -I -B anc/check_bcc.py   (or python3 -I -B check_bcc.py inside anc/)
Standard library only.
"""
from fractions import Fraction as Fr
from itertools import combinations, permutations

if not __debug__:
    raise SystemExit("Run without -O or -OO. All assertions must be active.")

NAME = "check_bcc.py"
CHECKS = 0
CONTROLS = 0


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


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def in_lattice(x):
    return (x[0] - x[1]) % 2 == 0 and (x[1] - x[2]) % 2 == 0


def lattice_box(r):
    return [(x, y, z) for x in range(-r, r + 1) for y in range(-r, r + 1)
            for z in range(-r, r + 1) if in_lattice((x, y, z))]


def circumcentre(w):
    """Exact circumcentre of four points (Cramer's rule)."""
    rows = [sub(w[k], w[0]) for k in (1, 2, 3)]
    rhs = [Fr(dot(w[k], w[k]) - dot(w[0], w[0]), 2) for k in (1, 2, 3)]
    d = det3(*rows)
    centre = []
    for j in range(3):
        m = [list(r) for r in rows]
        for i in range(3):
            m[i][j] = rhs[i]
        centre.append(Fr(det3(*m), d))
    return tuple(centre)


def power(x, c, r2):
    return sum((Fr(a) - b) ** 2 for a, b in zip(x, c)) - r2


def empty_circumsphere(w, pts):
    """True when no point of pts lies strictly inside the circumsphere of w."""
    c = circumcentre(w)
    r2 = power(w[0], c, 0)
    return all(power(x, c, r2) >= 0 for x in pts)


# ---------------------------------------------------------------- 1. superbase
V = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
ok("superbase: v0 + v1 + v2 + v3 = 0",
   add(add(V[0], V[1]), add(V[2], V[3])) == (0, 0, 0))
ok("superbase: |v_i|^2 = 3 and v_i.v_j = -1 for i != j",
   all(dot(V[i], V[j]) == (3 if i == j else -1)
       for i in range(4) for j in range(4)))
cell = [(x, y, z) for x in range(2) for y in range(2) for z in range(2)]
covolume_L = Fr(8, sum(1 for p in cell if in_lattice(p)))
ok("covolume of L is 4 (2 of the 8 residue classes mod 2) and "
   "|det(v1,v2,v3)| = 4, so v1, v2, v3 is a basis of L",
   covolume_L == 4 and abs(det3(V[1], V[2], V[3])) == 4
   and all(in_lattice(v) for v in V))

# ---------------------------------------------------------------- 2. tetrahedra
PERMS = list(permutations(range(4)))


def tet(pi, origin=(0, 0, 0)):
    w = [tuple(origin)]
    for k in range(3):
        w.append(add(w[-1], V[pi[k]]))
    return w


T0 = [tet(pi) for pi in PERMS]
ok("the 24 tetrahedra T_pi at 0 are distinct and non-degenerate",
   len({frozenset(t) for t in T0}) == 24
   and all(det3(sub(t[1], t[0]), sub(t[2], t[0]), sub(t[3], t[0])) != 0
           for t in T0))
ok("w_3 = -v_pi(3) for every pi",
   all(tet(pi)[3] == tuple(-a for a in V[pi[3]]) for pi in PERMS))

# The family of all translates T_pi + lam. A tetrahedron meeting the box at
# p has p - lam in T_pi, so |p - lam|_inf <= 2 by convexity. Translates with
# |lam|_inf <= 4 therefore suffice for the whole box |p|_inf <= 2.
family = set()
for lam in lattice_box(4):
    for pi in PERMS:
        family.add(frozenset(tet(pi, lam)))
family = sorted(tuple(sorted(t)) for t in family)
edge_val, face_val, vert_val = {}, {}, {}
for t in family:
    for e in combinations(t, 2):
        edge_val[e] = edge_val.get(e, 0) + 1
    for f in combinations(t, 3):
        face_val[f] = face_val.get(f, 0) + 1
    for p in t:
        vert_val[p] = vert_val.get(p, 0) + 1


def inner(p, r=2):
    return max(abs(a) for a in p) <= r


def valence(p, q):
    return edge_val[tuple(sorted((p, q)))]


ZERO = (0, 0, 0)
long_dirs = sorted({add(V[i], V[j]) for i in range(4) for j in range(4) if i != j})
short_dirs = sorted(set(V) | {tuple(-a for a in v) for v in V})
ok("6 edges from 0 along v_i + v_j, each of valence 4, squared length 4",
   len(long_dirs) == 6 and all(valence(ZERO, u) == 4 and dot(u, u) == 4
                               for u in long_dirs))
ok("8 edges from 0 along +-v_i, each of valence 6, squared length 3",
   len(short_dirs) == 8 and all(valence(ZERO, u) == 6 and dot(u, u) == 3
                                for u in short_dirs))
ok("no other edges at 0 (14 in all)",
   {q if p == ZERO else p for (p, q) in edge_val if ZERO in (p, q)}
   == set(long_dirs) | set(short_dirs))
inner_edges = [e for e in edge_val if inner(e[0]) and inner(e[1])]
ok("every edge in the box |x|_inf <= 2 (%d edges) has valence 4 if its squared "
   "length is 4 and 6 if it is 3" % len(inner_edges),
   all((dot(sub(p, q), sub(p, q)), c) in ((4, 4), (3, 6))
       for (p, q), c in ((e, edge_val[e]) for e in inner_edges)))
inner_verts = [p for p in vert_val if inner(p)]
ok("every vertex in the box (%d vertices) lies in exactly 24 tetrahedra"
   % len(inner_verts), all(vert_val[p] == 24 for p in inner_verts))
inner_faces = [f for f in face_val if all(inner(p) for p in f)]
ok("every triangle in the box (%d triangles) lies in exactly 2 tetrahedra"
   % len(inner_faces), all(face_val[f] == 2 for f in inner_faces))


def opposite_long_edges(t):
    longs = [e for e in combinations(t, 2) if valence(*e) == 4]
    shorts = [e for e in combinations(t, 2) if valence(*e) == 6]
    return (len(longs) == 2 and len(shorts) == 4
            and not set(longs[0]) & set(longs[1])
            and all(dot(sub(p, q), sub(p, q)) == 4 for p, q in longs))


ok("each T_pi has exactly two edges of valence 4, they are opposite, and the "
   "other four have valence 6",
   all(opposite_long_edges(t) for t in T0))
ok("each T_pi has squared edge lengths 3, 3, 3, 3, 4, 4",
   all(sorted(dot(sub(p, q), sub(p, q)) for p, q in combinations(t, 2))
       == [3, 3, 3, 3, 4, 4] for t in T0))

# ---------------------------------------------------------------- 3. empty spheres
# Coefficients: x = n1 v1 + n2 v2 + n3 v3 (n0 = 0) gives
# n1 = -(x2 + x3)/2, n2 = -(x1 + x3)/2, n3 = -(x1 + x2)/2.


def coefficients(x):
    n = (0, -(x[1] + x[2]) // 2, -(x[0] + x[2]) // 2, -(x[0] + x[1]) // 2)
    assert add(add(scale(n[1], V[1]), scale(n[2], V[2])), scale(n[3], V[3])) == x
    return n


def scale(a, v):
    return tuple(a * b for b in v)


def rhs_power(n, pi):
    total = 0
    for a in range(4):
        for b in range(a + 1, 4):
            d = n[pi[a]] - n[pi[b]]
            total += d * (d - 1)
    return total


# Quadratic polynomials in n1, n2, n3 (n0 = 0) as dicts from exponent tuples
# to rational coefficients.
def poly_mul(p, q):
    out = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            out[e] = out.get(e, 0) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def poly_add(p, q, sign=1):
    out = dict(p)
    for e, c in q.items():
        out[e] = out.get(e, 0) + sign * c
    return {e: c for e, c in out.items() if c != 0}


def var(i):
    """the coefficient n_i as a polynomial (n_0 = 0)"""
    if i == 0:
        return {}
    e = [0, 0, 0]
    e[i - 1] = 1
    return {tuple(e): Fr(1)}


def const(a):
    return {(0, 0, 0): Fr(a)} if a != 0 else {}


def coordinate_poly(j):
    """the j-th coordinate of x = n1 v1 + n2 v2 + n3 v3"""
    p = {}
    for i in (1, 2, 3):
        p = poly_add(p, poly_mul(const(V[i][j]), var(i)))
    return p


identity_ok = True
circum_ok = True
for pi, t in zip(PERMS, T0):
    c = circumcentre(t)
    r2 = power(t[0], c, 0)
    circum_ok = circum_ok and r2 == Fr(5, 4) and all(power(w, c, r2) == 0 for w in t)
    lhs = const(-r2)
    for j in range(3):
        diff = poly_add(coordinate_poly(j), const(c[j]), -1)
        lhs = poly_add(lhs, poly_mul(diff, diff))
    rhs = {}
    for a in range(4):
        for b in range(a + 1, 4):
            d = poly_add(var(pi[a]), var(pi[b]), -1)
            rhs = poly_add(rhs, poly_add(poly_mul(d, d), d, -1))
    identity_ok = identity_ok and lhs == rhs
ok("each T_pi has squared circumradius 5/4 (scaled: 1)", circum_ok)
ok("for each T_pi: |x - c|^2 - 5/4 = sum_{i before j} d_ij (d_ij - 1) as "
   "polynomials in n1, n2, n3, so for every lattice point", identity_ok)

BOX = 6
pts = lattice_box(BOX)
box_ok = True
min_positive = None
for pi, t in zip(PERMS, T0):
    c = circumcentre(t)
    verts = set(t)
    for x in pts:
        pw = power(x, c, Fr(5, 4))
        box_ok = box_ok and pw == rhs_power(coefficients(x), pi) and pw >= 0
        box_ok = box_ok and ((pw == 0) == (x in verts))
        if pw > 0 and (min_positive is None or pw < min_positive):
            min_positive = pw
ok("box |x|_inf <= %d (%d lattice points), all 24 T_pi: the power computed "
   "from coordinates equals the sum, is >= 0, and is 0 exactly at the four "
   "vertices" % (BOX, len(pts)), box_ok)
ok("smallest positive power is 2, so every other lattice point is at squared "
   "distance >= 5/4 + 2 = 13/4 (scaled: 13/5) from the circumcentre",
   min_positive == 2 and Fr(5, 4) + 2 == Fr(13, 4) and Fr(4, 5) * Fr(13, 4) == Fr(13, 5))
# d (d - 1) is a product of two consecutive integers, hence even, so the power is an
# even integer. The line below only illustrates this on a range.
ok("the power is an even integer (d (d - 1) is even, illustrated for |d| <= 50)",
   all((d * (d - 1)) % 2 == 0 for d in range(-50, 51)))

# ---------------------------------------------------------------- 4. squared norms
# Parity argument: an all-even vector has squared norm 4 (a^2 + b^2 + c^2), a
# multiple of 4. An all-odd vector has squared norm a sum of three odd squares,
# and every odd square is 1 mod 8, so the norm is 3 mod 8. Hence 5, 6 and 7 do
# not occur. A vector of squared norm <= 16 has |x_i| <= 4, so the box below
# gives the complete list of squared norms up to 16.
norms = sorted({dot(x, x) for x in lattice_box(4) if x != ZERO and dot(x, x) <= 16})
ok("the squared norms <= 16 of nonzero lattice vectors are 3, 4, 8, 11, 12, 16 "
   "(complete list)", norms == [3, 4, 8, 11, 12, 16])
ok("no squared norm strictly between 4 and 8", not any(4 < q < 8 for q in norms))
ok("parity argument: all-even vectors in the box have squared norm 0 mod 4, "
   "all-odd ones 3 mod 8, and none of 5, 6, 7 is of either kind",
   all(dot(x, x) % 4 == 0 if x[0] % 2 == 0 else dot(x, x) % 8 == 3
       for x in lattice_box(6))
   and all(q % 4 != 0 and q % 8 != 3 for q in (5, 6, 7)))


# ---------------------------------------------------------------- 5. cliques
def cliques_through_zero(squared):
    """All cliques containing 0 in the graph joining points whose squared
    distance lies in the set squared. Members of such a clique are
    neighbours of 0, so the enumeration is complete."""
    reach = max(squared)
    nbrs = [x for x in lattice_box(4) if dot(x, x) in squared and dot(x, x) <= reach]
    sizes = {1: [(ZERO,)]}
    k = 1
    while sizes[k]:
        nxt = set()
        for cl in sizes[k]:
            for p in nbrs:
                if p not in cl and all(dot(sub(p, q), sub(p, q)) in squared for q in cl):
                    nxt.add(tuple(sorted(cl + (p,))))
        k += 1
        sizes[k] = sorted(nxt)
    return {s: v for s, v in sizes.items() if v}


def clique_claims(squared):
    cl = cliques_through_zero(squared)
    counts = [len(cl.get(s, [])) for s in range(1, 6)]
    return (counts == [1, 14, 36, 24, 0]
            and {frozenset(c) for c in cl[4]} == {frozenset(t) for t in T0})


ok("cliques of G (squared distance 3 or 4) through 0: 1, 14, 36, 24 of sizes "
   "1, 2, 3, 4, no 5-clique, and the 4-cliques are exactly the 24 T_pi",
   clique_claims({3, 4}))
ok("within one parity class G has only axial steps (squared distance 4) and "
   "across classes only squared distance 3",
   all((dot(x, x) == 4) == (x[0] % 2 == 0)
       for x in lattice_box(4) if dot(x, x) in (3, 4)))


# The clique structure used in the proof: common neighbours of 0 and (2,0,0).
E1 = (2, 0, 0)
common = sorted(x for x in lattice_box(4)
                if dot(x, x) in (3, 4) and dot(sub(x, E1), sub(x, E1)) in (3, 4))
ok("the common neighbours of 0 and (2,0,0) in G are the four points (1, +-1, +-1)",
   common == sorted((1, a, b) for a in (1, -1) for b in (1, -1)))
ok("two of them are adjacent in G exactly when they differ in one sign",
   all((dot(sub(p, q), sub(p, q)) in (3, 4)) == (sum(a != b for a, b in zip(p, q)) == 1)
       for p, q in combinations(common, 2)))
FAMILY = {frozenset(t) for t in family}
T_ID = tet((0, 1, 2, 3))
ok("the four 4-cliques {0, (2,0,0), p, q} are tetrahedra of the triangulation, and for "
   "p, q = (1,1,1), (1,1,-1) it is T_pi with pi = (0,1,2,3)",
   all(frozenset((ZERO, E1, p, q)) in FAMILY for p, q in combinations(common, 2)
       if dot(sub(p, q), sub(p, q)) in (3, 4))
   and sum(1 for p, q in combinations(common, 2) if dot(sub(p, q), sub(p, q)) in (3, 4)) == 4
   and set(T_ID) == {ZERO, (1, 1, 1), E1, (1, 1, -1)})

# ---------------------------------------------------------------- 6. the eight points
Z = (Fr(1), Fr(1, 2), Fr(0))
ok("T_pi for pi = (0,1,2,3) has circumcentre z = (1, 1/2, 0) and squared circumradius 5/4",
   circumcentre(T_ID) == Z and power(ZERO, Z, 0) == Fr(5, 4))
# A lattice point at squared distance <= 21/4 from z has |x_i - z_i| < 3, so
# |x_i| <= 3, and the box |x|_inf <= 4 contains all of them.
near = sorted((power(x, Z, 0), x) for x in lattice_box(4) if power(x, Z, 0) <= Fr(21, 4))
within5 = [q for q, _ in near if q <= 5]
ok("exactly 8 lattice points at squared distance <= 5 from z: the four vertices at 5/4 "
   "and four points at 13/4",
   within5 == [Fr(5, 4)] * 4 + [Fr(13, 4)] * 4
   and {x for q, x in near if q == Fr(5, 4)} == set(T_ID))
ok("the next squared distance from z is 21/4 > 5",
   min(q for q, _ in near if q > Fr(13, 4)) == Fr(21, 4) and Fr(21, 4) > 5)
ok("scaled by s^2 = 4/5 these are 1, 13/5 and 21/5 > 4, and squared distance 5 is "
   "scaled distance 2, so N(z, 2) = 8 at covering radius 1",
   Fr(4, 5) * Fr(5, 4) == 1 and Fr(4, 5) * Fr(13, 4) == Fr(13, 5)
   and Fr(4, 5) * Fr(21, 4) == Fr(21, 5) > 4 and Fr(4, 5) * 5 == 4)


def gauss_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


# Machin's formula. The argument of (5 + i)^4 (239 - i) is 4 atan(1/5) - atan(1/239)
# modulo 2 pi, and this number lies in (-pi/2, pi/2) since 0 < atan(1/5) < 1/5.
# The product is a positive multiple of 1 + i, so 4 atan(1/5) - atan(1/239) = pi/4.
machin = (1, 0)
for factor in [(5, 1)] * 4 + [(239, -1)]:
    machin = gauss_mul(machin, factor)
ok("(5 + i)^4 (239 - i) = 114244 (1 + i), so pi = 16 atan(1/5) - 4 atan(1/239)",
   machin == (114244, 114244))


def atan_bounds(x, terms=12):
    """For 0 < x < 1 the series of atan x alternates with decreasing terms, so
    a partial sum with an even number of terms is a lower bound and one with
    an odd number of terms an upper bound."""
    partial = [Fr(0)]
    for j in range(2 * terms + 1):
        partial.append(partial[-1] + Fr((-1) ** j) * x ** (2 * j + 1) / (2 * j + 1))
    return partial[2 * terms], partial[2 * terms + 1]


lo5, hi5 = atan_bounds(Fr(1, 5))
lo239, hi239 = atan_bounds(Fr(1, 239))
PI_LO, PI_HI = 16 * lo5 - 4 * hi239, 16 * hi5 - 4 * lo239
ok("rational enclosure PI_LO < pi < PI_HI with PI_HI - PI_LO < 10^-15 and 3 < PI_LO",
   PI_LO < PI_HI and PI_HI - PI_LO < Fr(1, 10 ** 15) and PI_LO > 3)
ok("(4 pi/3) 2^3 / V with V = 32/(5 sqrt5) equals (5/3) sqrt5 pi",
   Fr(4, 3) * 8 * Fr(5, 32) == Fr(5, 3))


def value_between(lo, hi):
    """Whether lo < (5/3) sqrt5 pi < hi, for positive rationals lo, hi.
    (5/3) sqrt5 pi > lo iff sqrt5 > 3 lo/(5 pi), which follows from
    5 > (3 lo/(5 PI_LO))^2. (5/3) sqrt5 pi < hi follows from
    5 < (3 hi/(5 PI_HI))^2. Both are squared comparisons of rationals."""
    return 5 > (3 * lo / (5 * PI_LO)) ** 2 and 5 < (3 * hi / (5 * PI_HI)) ** 2


ok("8 < (5/3) sqrt5 pi: pi > 3 and 15 sqrt5 > 24 since 15^2 * 5 = 1125 > 576 = 24^2",
   PI_LO > 3 and 15 ** 2 * 5 > 24 ** 2 and value_between(Fr(8), Fr(12)))
ok("11.708 < (4 pi/3) 2^3 / V = (5/3) sqrt5 pi < 11.709",
   value_between(Fr(11708, 1000), Fr(11709, 1000)))

# ---------------------------------------------------------------- 7. inequalities
class Q10:
    """p + q sqrt10 with p, q rational."""

    def __init__(self, p, q=0):
        self.p, self.q = Fr(p), Fr(q)

    def __add__(self, o):
        o = o if isinstance(o, Q10) else Q10(o)
        return Q10(self.p + o.p, self.q + o.q)

    def __sub__(self, o):
        o = o if isinstance(o, Q10) else Q10(o)
        return Q10(self.p - o.p, self.q - o.q)

    def __mul__(self, o):
        o = o if isinstance(o, Q10) else Q10(o)
        return Q10(self.p * o.p + 10 * self.q * o.q, self.p * o.q + self.q * o.p)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = o if isinstance(o, Q10) else Q10(o)
        return self.p == o.p and self.q == o.q

    def sign(self):
        """Sign of p + q sqrt10, by squaring when p and q have opposite signs:
        p + q sqrt10 > 0 with p < 0 < q holds iff 10 q^2 > p^2, and with
        q < 0 < p iff p^2 > 10 q^2."""
        p, q = self.p, self.q
        if p >= 0 and q >= 0:
            return 0 if p == q == 0 else 1
        if p <= 0 and q <= 0:
            return -1
        if p < 0 < q:
            return (10 * q * q > p * p) - (10 * q * q < p * p)
        return (p * p > 10 * q * q) - (p * p < 10 * q * q)


SQRT10 = Q10(0, 1)
ok("sign test on tight cases: sqrt10 - 3 > 0 (10 > 9), sqrt10 - 19/6 < 0 (10 < 361/36), "
   "19/6 - sqrt10 > 0, 3 - sqrt10 < 0",
   Q10(-3, 1).sign() == 1 and Q10(Fr(-19, 6), 1).sign() == -1
   and Q10(Fr(19, 6), -1).sign() == 1 and Q10(3, -1).sign() == -1)
SQRT_8_5 = Q10(0, Fr(2, 5))          # sqrt(8/5) = 2 sqrt10 / 5
B = SQRT_8_5 - 1                     # b = sqrt(8/5) - 1
ok("sqrt(8/5) = 2 sqrt10/5: (2 sqrt10/5)^2 = 8/5 and it is positive",
   SQRT_8_5 * SQRT_8_5 == Q10(Fr(8, 5)) and SQRT_8_5.sign() == 1)
ok("b > 0: b = -1 + (2/5) sqrt10 and (2/5)^2 10 = 8/5 > 1",
   B.sign() == 1 and Fr(2, 5) ** 2 * 10 > 1)
# s sqrt8 = 2 sqrt(8/5): both are positive and (s sqrt8)^2 = (4/5) 8 = 32/5 = 4 (8/5).
ok("s sqrt8 = 2 sqrt(8/5) (squares 32/5 on both sides)",
   Fr(4, 5) * 8 == Fr(32, 5) and (2 * SQRT_8_5) * (2 * SQRT_8_5) == Q10(Fr(32, 5)))
ok("2 sqrt(8/5) - 2b = 2 (exact identity)", 2 * SQRT_8_5 - 2 * B == Q10(2))
ok("sqrt10 b = 4 - sqrt10 (exact identity)", SQRT10 * B == Q10(4, -1))
# 4 - sqrt10 < 1 iff 3 < sqrt10 iff 9 < 10 (both sides positive).
ok("sqrt10 b < 1: 1 - (4 - sqrt10) = -3 + sqrt10 > 0 since 9 < 10",
   (Q10(1) - SQRT10 * B).sign() == 1 and 3 ** 2 < 10)
# 4b < sqrt(12/5): 4b > 0, so square. (4b)^2 = 16 b^2 and
# b^2 = 13/5 - (4/5) sqrt10, so (4b)^2 = 208/5 - (64/5) sqrt10, and
# (4b)^2 < 12/5 iff 196/5 < (64/5) sqrt10 iff 196^2 < 64^2 * 10.
ok("b^2 = 13/5 - (4/5) sqrt10", B * B == Q10(Fr(13, 5), Fr(-4, 5)))
ok("4b < sqrt(12/5): 4b > 0 and (4b)^2 = 208/5 - (64/5) sqrt10 < 12/5, "
   "i.e. 196^2 = 38416 < 40960 = 64^2 * 10",
   (4 * B).sign() == 1 and (4 * B) * (4 * B) == Q10(Fr(208, 5), Fr(-64, 5))
   and (Q10(Fr(12, 5)) - (4 * B) * (4 * B)).sign() == 1
   and 196 ** 2 < 64 ** 2 * 10)
# s sqrt3 = sqrt(12/5) since s^2 3 = 12/5. (2b)^2 = 52/5 - (16/5) sqrt10 < 12/5
# iff 8 < (16/5) sqrt10 iff 40 < 16 sqrt10 iff 1600 < 2560.
ok("2b < s sqrt3 = sqrt(12/5): (2b)^2 = 52/5 - (16/5) sqrt10 < 12/5, "
   "i.e. 40^2 = 1600 < 2560 = 16^2 * 10",
   Fr(4, 5) * 3 == Fr(12, 5) and (2 * B).sign() == 1
   and (2 * B) * (2 * B) == Q10(Fr(52, 5), Fr(-16, 5))
   and (Q10(Fr(12, 5)) - (2 * B) * (2 * B)).sign() == 1
   and 40 ** 2 < 16 ** 2 * 10)


def cutoff_survives(t):
    """Two points at unscaled squared distance 8 (distance s sqrt8 = 2 sqrt(8/5))
    each moved by less than t stay at distance > s sqrt8 - 2t. The claim is
    that this lower bound is >= 2."""
    return (2 * SQRT_8_5 - 2 * t - 2).sign() >= 0


ok("non-edge pairs (unscaled squared distance >= 8) stay at distance > 2 for "
   "displacements < b: s sqrt8 - 2b >= 2", cutoff_survives(B))

# ---------------------------------------------------------------- controls
detected("at displacement b + 1/1000 two points at squared distance 8, moved "
         "towards each other, stay at distance >= 2",
         cutoff_survives(B + Fr(1, 1000)))
detected("with squared distances 3, 4 and 8 admitted, the clique counts and "
         "the identification of the 4-cliques still hold",
         clique_claims({3, 4, 8}))
bad = [(0, 0, 0), (2, 0, 0), (0, 2, 0), (1, 1, 1)]
detected("the tetrahedron 0, (2,0,0), (0,2,0), (1,1,1) has an empty "
         "circumsphere (the point (1,1,-1) lies inside)",
         empty_circumsphere(bad, lattice_box(4)))
detected("11.709 < (5/3) sqrt5 pi < 11.710", value_between(Fr(11709, 1000), Fr(11710, 1000)))
ok("the same emptiness test accepts every T_pi",
   all(empty_circumsphere(t, lattice_box(4)) for t in T0))

print("%s: all %d checks passed, %d controls detected" % (NAME, CHECKS, CONTROLS))
