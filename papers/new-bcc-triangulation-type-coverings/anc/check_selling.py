"""Exact checks of the lattice lemmas behind the proof of Bambah's theorem.

A three-dimensional lattice is given by three integer basis vectors b1, b2, b3
in Z^m (m = 3, or m = 4 for the hexagonal prism lattices, whose hexagonal
layer is spanned by (1,-1,0,0) and (0,1,-1,0)). Only inner products are used,
so everything is exact integer and fraction arithmetic. A superbase is a
quadruple v0, v1, v2, v3 with v0 + v1 + v2 + v3 = 0 such that v1, v2, v3 is a
basis. It is obtuse if v_i.v_j <= 0 for all i != j, and lambda_ij = -v_i.v_j.

The family: Z^3, the fcc lattice, the bcc lattice in three bases and scaled by
3, three hexagonal prism lattices, and 160 lattices with random integer bases
(entries in -4..4) drawn by a fixed linear congruential generator, so the
output does not depend on the Python version.

Checked for every lattice of the family:
 1. Selling's reduction, starting from (-(b1+b2+b3), b1, b2, b3): while some
    v_i.v_j > 0, replace (v_i, v_j, v_k, v_l) by (-v_i, v_j, v_k + v_i,
    v_l + v_i). Each step keeps the sum 0 and the Gram determinant of
    (v1, v2, v3), and lowers |v0|^2 + ... + |v3|^2 by exactly 2 v_i.v_j > 0.
    The procedure ends at an obtuse superbase.
 2. For x = n0 v0 + ... + n3 v3: |x|^2 = sum_{i<j} lambda_ij (n_i - n_j)^2, as
    an identity of polynomials in n0, ..., n3 and by evaluation in coordinates
    on a box.
 3. For each of the 24 permutations pi, with w_0 = 0, w_k = v_pi(0) + ... +
    v_pi(k-1) and l_pi(x) = sum_{i before j} lambda_ij (n_i - n_j):
    |x|^2 - l_pi(x) = sum_{i before j} lambda_ij d_ij (d_ij - 1), d_ij = n_i - n_j,
    as polynomials, l_pi vanishes on w_0 and equals |w_k|^2 at w_k, and
    l_pi(x) = 2 c.x with c the exact circumcentre of T_pi = conv(w_0, ..., w_3).
    On a box the power |x - c|^2 - R^2, computed in coordinates, equals the
    sum and is >= 0. With lambda_ij >= 0 the sum is >= 0 for all integer n,
    so the circumsphere of T_pi is empty.
 4. For every superbase met (also before the reduction), in the 24 tetrahedra
    T_pi at 0 each of the 8 vectors +-v_i is a vertex of 6 and each of the 6
    vectors v_i + v_j of 4. In each T_pi the edges w_0 w_1, w_1 w_2, w_2 w_3,
    w_3 w_0 are v_pi(0), ..., v_pi(3) and the two opposite edges w_0 w_2,
    w_1 w_3 are v_pi(0) + v_pi(1) and v_pi(1) + v_pi(2).
 5. Each T_pi has Gram determinant of (w_1, w_2, w_3) equal to that of
    (v1, v2, v3), so volume det/6. Every permutation is a cyclic rotation of
    exactly one of the six with pi(3) = 3, and T_rot = T_pi - w_k, so these six
    represent the classes and their volumes add up to the determinant. Their
    twelve pairs of a tetrahedron and one of its two edges w_0 w_2, w_1 w_3 fall
    four into each of the three classes {v_i + v_j, v_k + v_l}.
 6. mu^2 := the largest squared circumradius of the 24 tetrahedra, a rational
    number. Each circumcentre has distance exactly R_pi from the lattice (no
    lattice point is closer, by 3), so the covering radius is at least mu.
    The reverse inequality comes from the triangulation and the inequality
    min_i |y - p_i|^2 <= R^2 for y in a simplex with vertices p_i on a sphere
    of radius R, which are proved in the paper and not checked here.
 7. Bambah's inequality 125 det^2 <= 1024 (mu^2)^3, exactly, with equality
    for the members similar to bcc and only for them (on the family, equality
    holds exactly when the six lambda_ij of the reduced superbase are equal).

Controls (planted false statements that the same checks must reject): for
every superbase of the family with some v_i.v_j > 0, the order starting with
i, j and the point x = v_j give power -2 v_i.v_j < 0, so the emptiness test
fails, and Bambah's inequality with 126 in place of 125 fails for bcc.

Run: python3 -I -B anc/check_selling.py   (or python3 -I -B check_selling.py inside anc/)
Standard library only.
"""
from fractions import Fraction as Fr
from itertools import permutations, product

if not __debug__:
    raise SystemExit("Run without -O or -OO. All assertions must be active.")

NAME = "check_selling.py"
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


def neg(x):
    return tuple(-a for a in x)


def comb(coeffs, vecs):
    out = tuple(0 for _ in vecs[0])
    for a, v in zip(coeffs, vecs):
        out = add(out, tuple(a * b for b in v))
    return out


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def gram(vecs):
    return [[dot(a, b) for b in vecs] for a in vecs]


def gram_det(vecs):
    return det3(gram(vecs))


def solve3(m, rhs):
    d = det3(m)
    out = []
    for j in range(3):
        mj = [list(r) for r in m]
        for i in range(3):
            mj[i][j] = rhs[i]
        out.append(Fr(det3(mj), d))
    return out


# ---------------------------------------------------------------- the family
class LCG:
    """64-bit linear congruential generator (Knuth's MMIX constants)."""

    def __init__(self, seed):
        self.x = seed % 2 ** 64

    def below(self, n):
        self.x = (6364136223846793005 * self.x + 1442695040888963407) % 2 ** 64
        return (self.x >> 33) % n


def family():
    lat = [("Z^3", [(1, 0, 0), (0, 1, 0), (0, 0, 1)]),
           ("fcc", [(1, 1, 0), (1, 0, 1), (0, 1, 1)]),
           ("bcc", [(1, -1, -1), (-1, 1, -1), (-1, -1, 1)]),
           ("bcc (skew basis)", [(1, 1, 1), (2, 0, 0), (0, 2, 0)]),
           ("bcc (another basis)", [(1, -1, -3), (-1, -1, -1), (-4, -2, 2)]),
           ("3 bcc", [(3, 3, 3), (6, 0, 0), (3, -3, 3)]),
           ("hexagonal prism, height 1", [(1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 0, 1)]),
           ("hexagonal prism, height 2", [(1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 0, 2)]),
           ("sheared prism", [(1, -1, 0, 0), (0, 1, -1, 0), (1, 0, 0, 1)])]
    rng = LCG(20261227)
    count = 0
    while count < 160:
        basis = [tuple(rng.below(9) - 4 for _ in range(3)) for _ in range(3)]
        if det3(basis) != 0:
            lat.append(("random %d" % count, basis))
            count += 1
    return lat


PERMS = list(permutations(range(4)))


def superbase(basis):
    b1, b2, b3 = basis
    return [neg(add(add(b1, b2), b3)), b1, b2, b3]


def positive_pair(sb):
    for i in range(4):
        for j in range(i + 1, 4):
            if dot(sb[i], sb[j]) > 0:
                return i, j
    return None


def selling(sb):
    """Selling's reduction with the checks of item 1. Returns the obtuse
    superbase and the number of steps."""
    steps = 0
    g0 = gram_det(sb[1:])
    if g0 == 0:
        raise AssertionError("not a basis")
    while True:
        pair = positive_pair(sb)
        if pair is None:
            return sb, steps
        i, j = pair
        k, l = [m for m in range(4) if m not in (i, j)]
        before = sum(dot(v, v) for v in sb)
        drop = 2 * dot(sb[i], sb[j])
        new = list(sb)
        new[i], new[k], new[l] = neg(sb[i]), add(sb[k], sb[i]), add(sb[l], sb[i])
        sb = new
        if not (valence_pattern(sb) and edge_types(sb)):
            raise AssertionError("valence or edge type failed in Selling reduction")
        steps += 1
        if not (comb((1, 1, 1, 1), sb) == tuple(0 for _ in sb[0])
                and gram_det(sb[1:]) == g0 != 0
                and before - sum(dot(v, v) for v in sb) == drop > 0
                and steps < 10000):
            raise AssertionError("Selling step failed at step %d" % steps)


def lam(sb):
    return [[0 if i == j else -dot(sb[i], sb[j]) for j in range(4)] for i in range(4)]


# Quadratic polynomials in n0..n3 as dicts {exponent tuple: coefficient}.
def p_add(p, q, c=1):
    out = dict(p)
    for e, a in q.items():
        out[e] = out.get(e, 0) + c * a
    return {e: a for e, a in out.items() if a != 0}


def p_mul(p, q):
    out = {}
    for e1, a in p.items():
        for e2, b in q.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            out[e] = out.get(e, 0) + a * b
    return {e: a for e, a in out.items() if a != 0}


def p_var(i):
    e = [0, 0, 0, 0]
    e[i] = 1
    return {tuple(e): 1}


def norm_poly(sb):
    """|n0 v0 + ... + n3 v3|^2 from the inner products."""
    p = {}
    for i in range(4):
        for j in range(4):
            p = p_add(p, p_mul(p_var(i), p_var(j)), dot(sb[i], sb[j]))
    return p


def selling_form_poly(L):
    p = {}
    for i in range(4):
        for j in range(i + 1, 4):
            d = p_add(p_var(i), p_var(j), -1)
            p = p_add(p, p_mul(d, d), L[i][j])
    return p


def l_pi_poly(L, pi):
    p = {}
    for a in range(4):
        for b in range(a + 1, 4):
            p = p_add(p, p_add(p_var(pi[a]), p_var(pi[b]), -1), L[pi[a]][pi[b]])
    return p


def power_sum_poly(L, pi):
    p = {}
    for a in range(4):
        for b in range(a + 1, 4):
            d = p_add(p_var(pi[a]), p_var(pi[b]), -1)
            p = p_add(p, p_add(p_mul(d, d), d, -1), L[pi[a]][pi[b]])
    return p


def l_pi(L, pi, n):
    return sum(L[pi[a]][pi[b]] * (n[pi[a]] - n[pi[b]])
               for a in range(4) for b in range(a + 1, 4))


def power_sum(L, pi, n):
    total = 0
    for a in range(4):
        for b in range(a + 1, 4):
            d = n[pi[a]] - n[pi[b]]
            total += L[pi[a]][pi[b]] * d * (d - 1)
    return total


def vertex_coeffs(pi):
    """coefficient vectors n of w_0, ..., w_3"""
    out = []
    for k in range(4):
        n = [0, 0, 0, 0]
        for a in range(k):
            n[pi[a]] = 1
        out.append(tuple(n))
    return out


def circumcentre(sb, pi):
    """c = g1 v1 + g2 v2 + g3 v3 with 2 c.w_k = |w_k|^2, k = 1, 2, 3.
    Returns the coefficients and R^2 = |c|^2."""
    w = [comb(n, sb) for n in vertex_coeffs(pi)]
    m = [[2 * dot(sb[a], w[k]) for a in (1, 2, 3)] for k in (1, 2, 3)]
    g = solve3(m, [dot(w[k], w[k]) for k in (1, 2, 3)])
    r2 = sum(g[a] * g[b] * dot(sb[a + 1], sb[b + 1]) for a in range(3) for b in range(3))
    return g, r2


BOX = [(0,) + n for n in product(range(-2, 3), repeat=3)]


def empty_on_box(sb, pi):
    """The emptiness test: the power |x|^2 - l_pi(x) of every box point is >= 0."""
    L = lam(sb)
    return all(dot(comb(n, sb), comb(n, sb)) - l_pi(L, pi, n) >= 0 for n in BOX)


def valence_pattern(sb):
    count = {}
    for pi in PERMS:
        for n in vertex_coeffs(pi)[1:]:
            x = comb(n, sb)
            count[x] = count.get(x, 0) + 1
    singles = [sb[i] for i in range(4)] + [neg(sb[i]) for i in range(4)]
    pairs = [add(sb[i], sb[j]) for i in range(4) for j in range(i + 1, 4)]
    return (len(set(singles + pairs)) == 14 and len(count) == 14
            and all(count[x] == 6 for x in singles)
            and all(count[x] == 4 for x in pairs))


def edge_types(sb):
    for pi in PERMS:
        w = [comb(n, sb) for n in vertex_coeffs(pi)]
        diff = lambda a, b: tuple(x - y for x, y in zip(w[a], w[b]))
        if not ([diff(1, 0), diff(2, 1), diff(3, 2), diff(0, 3)] == [sb[pi[k]] for k in range(4)]
                and diff(2, 0) == add(sb[pi[0]], sb[pi[1]])
                and diff(3, 1) == add(sb[pi[1]], sb[pi[2]])):
            return False
    return True


def rotate(pi, k):
    return pi[k:] + pi[:k]


# ---------------------------------------------------------------- run
LATTICES = family()
total_steps = 0
results = {key: True for key in ("selling", "obtuse", "id9poly", "id9box",
                                 "id10poly", "lvert", "lcentre", "box10",
                                 "valence", "volumes", "classes", "mu",
                                 "bambah", "equality")}
control_verdicts = []
witness_ok = True
bcc_members = []
eq_members = []
for name, basis in LATTICES:
    sb0 = superbase(basis)
    if not (valence_pattern(sb0) and edge_types(sb0)):
        results["valence"] = False
    pair = positive_pair(sb0)
    if pair is not None:
        # control: start the order with i, j and take x = v_j
        i, j = pair
        pi = (i, j) + tuple(m for m in range(4) if m not in (i, j))
        n = tuple(1 if m == j else 0 for m in range(4))
        L0 = lam(sb0)
        pw = dot(sb0[j], sb0[j]) - l_pi(L0, pi, n)
        if not (pw == -2 * dot(sb0[i], sb0[j]) < 0 and power_sum(L0, pi, n) == pw):
            witness_ok = False
        control_verdicts.append(empty_on_box(sb0, pi))
    sb, steps = selling(sb0)
    total_steps += steps
    L = lam(sb)
    if not empty_on_box(sb, (0, 1, 2, 3)):
        raise AssertionError("emptiness control rejected a reduced superbase")
    if not all(L[i][j] >= 0 for i in range(4) for j in range(4)):
        results["obtuse"] = False
    if not (valence_pattern(sb) and edge_types(sb)):
        results["valence"] = False
    if norm_poly(sb) != selling_form_poly(L):
        results["id9poly"] = False
    det2 = gram_det(sb[1:])
    for n in BOX:
        x = comb(n, sb)
        if dot(x, x) != sum(L[i][j] * (n[i] - n[j]) ** 2
                            for i in range(4) for j in range(i + 1, 4)):
            results["id9box"] = False
    mu2 = None
    for pi in PERMS:
        if p_add(norm_poly(sb), l_pi_poly(L, pi), -1) != power_sum_poly(L, pi):
            results["id10poly"] = False
        vc = vertex_coeffs(pi)
        w = [comb(n, sb) for n in vc]
        if not all(l_pi(L, pi, n) == dot(x, x) for n, x in zip(vc, w)):
            results["lvert"] = False
        g, r2 = circumcentre(sb, pi)
        centre = comb(g, sb[1:])
        if dot(centre, centre) != r2:
            raise AssertionError("squared circumradius disagrees with the centre")
        c_dot = [sum(g[a] * dot(sb[a + 1], v) for a in range(3)) for v in sb]
        # l_pi(v_m) = 2 c.v_m for the four superbase vectors (n = unit vector)
        units = [tuple(1 if m == q else 0 for m in range(4)) for q in range(4)]
        if not all(l_pi(L, pi, u) == 2 * c_dot[q] for q, u in enumerate(units)):
            results["lcentre"] = False
        for n in BOX:
            x = comb(n, sb)
            cx = sum(g[a] * dot(sb[a + 1], x) for a in range(3))
            pw = dot(x, x) - 2 * cx          # = |x - c|^2 - R^2
            if pw != power_sum(L, pi, n) or pw < 0:
                results["box10"] = False
        if gram_det(w[1:]) != det2:
            results["volumes"] = False
        mu2 = r2 if mu2 is None else max(mu2, r2)
        # the circumcentre is at distance exactly R from the lattice: the
        # vertices are at distance R and the power sum is >= 0 elsewhere
        if not (all(dot(x, x) - 2 * sum(g[a] * dot(sb[a + 1], x) for a in range(3)) == 0
                    for x in w) and isinstance(r2, Fr) and r2 > 0):
            results["mu"] = False
    for pi in PERMS:
        reps = [rotate(pi, k) for k in range(4) if rotate(pi, k)[3] == 3]
        if len(reps) != 1:
            results["classes"] = False
        vc = vertex_coeffs(pi)
        for k in range(4):
            shifted = {tuple(a - b for a, b in zip(comb(n, sb), comb(vc[k], sb))) for n in vc}
            if shifted != {comb(n, sb) for n in vertex_coeffs(rotate(pi, k))}:
                results["classes"] = False
    if not 125 * det2 <= 1024 * mu2 ** 3:
        results["bambah"] = False
    all_equal = len({L[i][j] for i in range(4) for j in range(i + 1, 4)}) == 1
    equality = 125 * det2 == 1024 * mu2 ** 3
    if equality != all_equal:
        results["equality"] = False
    if equality:
        eq_members.append(name)
    if name.startswith("bcc") or name == "3 bcc":
        bcc_members.append((name, det2, mu2))

N = len(LATTICES)
ok("family of %d lattices: Selling steps keep the sum 0 and the Gram "
   "determinant, and lower the sum of squared lengths by exactly 2 v_i.v_j > 0 "
   "(%d steps in all)" % (N, total_steps), results["selling"] and total_steps > 0)
ok("Selling's reduction ends at an obtuse superbase for every lattice", results["obtuse"])
ok("|x|^2 = sum_{i<j} lambda_ij (n_i - n_j)^2 as polynomials in n0, ..., n3, "
   "for every reduced superbase", results["id9poly"])
ok("the same identity evaluated in coordinates on the box n0 = 0, "
   "-2 <= n1, n2, n3 <= 2 (125 points)", results["id9box"])
ok("for all 24 orders: |x|^2 - l_pi(x) = sum_{i before j} lambda_ij d_ij (d_ij - 1) "
   "as polynomials, so the power is >= 0 at every lattice point", results["id10poly"])
ok("for all 24 orders: l_pi(w_k) = |w_k|^2 at the four vertices", results["lvert"])
ok("for all 24 orders: l_pi(x) = 2 c.x with c the exact circumcentre of T_pi",
   results["lcentre"])
ok("for all 24 orders on the box: |x - c|^2 - R^2 computed in coordinates equals "
   "the sum and is >= 0", results["box10"])
ok("valence pattern for every superbase met, before and after reduction: "
   "+-v_i in 6 of the 24 tetrahedra at 0, v_i + v_j in 4, and in each T_pi the "
   "opposite edges w_0 w_2, w_1 w_3 are v_pi(0) + v_pi(1), v_pi(1) + v_pi(2) and the "
   "other four are v_pi(0), ..., v_pi(3)", results["valence"])
ok("each T_pi has the Gram determinant of the lattice basis, so volume det/6",
   results["volumes"])
ok("each order is a cyclic rotation of exactly one order with pi(3) = 3, and "
   "T_rot = T_pi - w_k, so the six tetrahedra with pi(3) = 3 have volumes adding "
   "up to det", results["classes"])
# The L-edges are found from the vertices: an edge whose coefficient difference,
# shifted to have minimum 0, is the indicator of a two-element set I is a
# translate of sum_{i in I} v_i, and its class is {I, complement of I}.
incidences = {}
two_opposite = True
for pi in PERMS:
    if pi[3] == 3:
        vc = vertex_coeffs(pi)
        l_edges = []
        for a in range(4):
            for b in range(a + 1, 4):
                diff = [x - y for x, y in zip(vc[b], vc[a])]
                ind = [x - min(diff) for x in diff]
                if sorted(ind) == [0, 0, 1, 1]:
                    l_edges.append((a, b))
                    pair = frozenset(i for i in range(4) if ind[i] == 1)
                    cls = frozenset((pair, frozenset(range(4)) - pair))
                    incidences[cls] = incidences.get(cls, 0) + 1
        two_opposite = two_opposite and len(l_edges) == 2 and not set(l_edges[0]) & set(l_edges[1])
ok("the six T_pi with pi(3) = 3 each have exactly two edges of the form v_i + v_j, they are "
   "opposite, and the twelve pairs of a tetrahedron and such an edge fall four into each of "
   "the three classes {v_i + v_j, v_k + v_l}",
   two_opposite and sorted(incidences.values()) == [4, 4, 4] and len(incidences) == 3)
ok("mu^2 = largest squared circumradius is a positive rational, and each "
   "circumcentre has the four vertices at distance R (no lattice point is "
   "closer, by the identity above with lambda_ij >= 0)",
   results["mu"])
ok("Bambah: 125 det^2 <= 1024 (mu^2)^3 exactly for all %d lattices" % N,
   results["bambah"])
ok("equality holds exactly for the lattices whose reduced lambda_ij are all "
   "equal: %s" % ", ".join(eq_members), results["equality"])
ok("the four bcc members give equality, with mu^2 = 5/4 for the unscaled bcc",
   len(bcc_members) == 4 and all(125 * d2 == 1024 * m2 ** 3 for _, d2, m2 in bcc_members)
   and [m2 for nm, _, m2 in bcc_members if nm == "bcc"] == [Fr(5, 4)]
   and sorted(eq_members) == sorted(nm for nm, _, _ in bcc_members))

# ---------------------------------------------------------------- controls
ok("%d superbases of the family have some v_i.v_j > 0 before reduction, and for "
   "each the order i, j, ... and the point x = v_j give power exactly "
   "-2 v_i.v_j < 0" % len(control_verdicts), len(control_verdicts) > 0 and witness_ok)
detected("the emptiness test accepts at least one of these %d superbases "
         "(it rejects all of them)" % len(control_verdicts), any(control_verdicts))
bcc_d2, bcc_mu2 = [(d2, m2) for nm, d2, m2 in bcc_members if nm == "bcc"][0]
detected("Bambah's inequality with 126 in place of 125 holds for bcc",
         126 * bcc_d2 <= 1024 * bcc_mu2 ** 3)

print("%s: all %d checks passed, %d controls detected" % (NAME, CHECKS, CONTROLS))
