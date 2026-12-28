"""Exact checks of the one-variable inequality behind the opposite-edge theorem.

D0 is the tetrahedron with vertices (+-2/sqrt5, 0, 1/sqrt5), (0, +-2/sqrt5, -1/sqrt5).
Standard library only. Three kinds of exact arithmetic are used: integers and
fractions, numbers p + q sqrt5 with p, q rational (signs decided by squaring),
and rational functions of T = tan(sigma/2) with rational coefficients, kept in
lowest terms, so that two of them are equal exactly when their reduced forms
agree. On 0 < sigma < pi/2, that is 0 < T < 1,
    sin(sigma) = 2T/(1+T^2), cos(sigma) = (1-T^2)/(1+T^2), tan(sigma) = 2T/(1-T^2),
and d/dsigma = ((1+T^2)/2) d/dT, while d/dsigma atan(u) = (du/dsigma)/(1+u^2).
The program checks sin^2 + cos^2 = 1, tan = sin/cos, d sin = cos, d cos = -sin
and d tan = 1 + tan^2. It applies the rule for atan to tan(sigma)/2.
All identities below are linear in a coefficient k, so the
part free of k and the coefficient of k are checked separately.

Checked:
 1. The data of D0, computed in integers on the copy sqrt5 D0, whose vertices
    are (+-2, 0, 1), (0, +-2, -1): the vertices lie on the unit sphere, the two
    opposite long edges have length 4/sqrt5 and are perpendicular, the four
    other edges have length sqrt(12/5), the dihedral angles have cosine 0 at
    the long edges and 1/2 at the others, the volume is 16/(15 sqrt5), and
    every altitude is sqrt(8/5). Then c = vol(D0)/5 = 16/(75 sqrt5),
    V = 6 vol(D0) = 32/(5 sqrt5) and (4 pi/3)/V = 5 sqrt5 pi/24.
 2. With s = sin(sigma): d/dsigma [sin^2 cos] = s(2 - 3s^2),
    d/dsigma atan(tan(sigma)/2) = 2/(4 - 3s^2), and for
    phi_k(sigma) = (4/3) sin^2(sigma) cos(sigma) + 4k atan(tan(sigma)/2) the
    identity (4 - 3s^2) phi_k'(sigma) = (4/3) p(s) + 8k with
    p(s) = s(2 - 3s^2)(4 - 3s^2), so (4 - 3s^2) phi_c' = psi(s) := (4/3) p(s) + 8c.
 3. p(s) = 9s^5 - 18s^3 + 8s, p'(s) = q(s^2) with q(t) = 45t^2 - 54t + 8,
    q(2/3) = -8, q(1) = -1, and q is convex, so q < 0 on [2/3, 1].
    2/3 < 4/5 < 1, psi(2/sqrt5) = 0 and phi_c(atan 2) = (5 + pi) c.
 4. Other coefficients k: p(1) = -1, p(s) + 1 = (1 - s)(1 + 9s(s+1)^2(1-s)),
    the limit of phi_k at pi/2 from below is 2 pi k, along the curve
    t = 4 atan(tan(sigma)/2), w = (4/3) sin^2(sigma) cos(sigma) one has
    dt/dsigma = 8/(4 - 3s^2) > 0 and dw/dt = p(s)/6, and at s^2 = 2/3
    w = 8/(9 sqrt3) and t = 2 arccos(1/3).
 5. The positive splitting: rational bounds 1979/630 < pi < 22/7 from
    x^4 (1-x)^4 = (1 + x^2)(x^6 - 4x^5 + 5x^4 - 4x^2 + 4) - 4 (so the integral of
    x^4 (1-x)^4/(1+x^2) over [0,1] is 22/7 - pi, and it lies strictly between 0
    and the integral 1/630 of x^4 (1-x)^4), hence 1/2 - pi/10 > 13/70 > 0. Four
    weights 1/2 + (pi/2 - a_i)/5 with a_1 + ... + a_4 = 2 pi add up to 2, and the
    two weights of a tetrahedron add up to 1 + (pi - a - a')/5.
 6. The coefficient is forced. For the inscribed disphenoids D(sigma) with
    vertices (+-sin sigma, 0, cos sigma), (0, +-sin sigma, -cos sigma) the volume
    and the dihedral angles at the upper and lower horizontal edges are computed
    from the coordinates: vol = (4/3) sin^2 cos and alpha = alpha' =
    2 atan(tan(sigma)/2), so vol(D(sigma)) + k (alpha + alpha') = phi_k(sigma).
    At tan(sigma) = 2, where D(sigma) = D0 and T = (sqrt5 - 1)/2,
    phi_k'(sigma) = 5 (k - c) exactly (and the derivative of vol + k (alpha + alpha')
    computed from the coordinates has the same value, 8 (k - c)/(4 - 12/5)). It is
    zero only for k = c, positive for k > c and negative for k < c, so with any
    other coefficient the inequality fails on one side of D0.
Facts that involve pi only through atan(1) = pi/4, atan(+infinity) = pi/2 or
arccos are reduced to their algebraic content, and the reduction is stated in a
comment at the place where it is used.

Controls (planted false statements that the same checks must reject): the
coefficients vol(D0)/4.9 and vol(D0)/5.1 do not make phi_k stationary at D0
(they fail on opposite sides), psi with c replaced by vol(D0)/4.9 does not
vanish at 2/sqrt5, the identity of item 2 with 4 - 2s^2 in place of 4 - 3s^2 is
rejected, q is not negative on [1/10, 1], and the splitting with coefficient
3/5 in place of 1/5 has weights that can be negative.

Run: python3 -I -B anc/check_inequality.py   (or python3 -I -B check_inequality.py inside anc/)
"""
from fractions import Fraction as Fr

if not __debug__:
    raise SystemExit("Run without -O or -OO. All assertions must be active.")

NAME = "check_inequality.py"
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


# ---------------------------------------------------------------- exact numbers p + q sqrt5
class Q5:
    """p + q sqrt5 with p, q rational."""

    def __init__(self, p, q=0):
        self.p, self.q = Fr(p), Fr(q)

    @staticmethod
    def of(x):
        return x if isinstance(x, Q5) else Q5(x)

    def __add__(self, o):
        o = Q5.of(o)
        return Q5(self.p + o.p, self.q + o.q)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.p, -self.q)

    def __sub__(self, o):
        return self + (-Q5.of(o))

    def __rsub__(self, o):
        return Q5.of(o) - self

    def __mul__(self, o):
        o = Q5.of(o)
        return Q5(self.p * o.p + 5 * self.q * o.q, self.p * o.q + self.q * o.p)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Q5.of(o)
        norm = o.p * o.p - 5 * o.q * o.q          # nonzero unless o = 0
        if norm == 0:
            raise ZeroDivisionError("division by 0 in Q(sqrt5)")
        return self * Q5(o.p / norm, -o.q / norm)

    def __rtruediv__(self, o):
        return Q5.of(o) / self

    def __eq__(self, o):
        o = Q5.of(o)
        return self.p == o.p and self.q == o.q

    def sign(self):
        """Sign of p + q sqrt5, by squaring when p and q have opposite signs:
        with p < 0 < q it is positive iff 5 q^2 > p^2, with q < 0 < p iff
        p^2 > 5 q^2."""
        p, q = self.p, self.q
        if p >= 0 and q >= 0:
            return 0 if p == q == 0 else 1
        if p <= 0 and q <= 0:
            return -1
        if p < 0 < q:
            return (5 * q * q > p * p) - (5 * q * q < p * p)
        return (p * p > 5 * q * q) - (p * p < 5 * q * q)


SQRT5 = Q5(0, 1)
ok("sign test on tight cases: sqrt5 - 11/5 > 0 (5 > 121/25), sqrt5 - 9/4 < 0 (5 < 81/16), "
   "9/4 - sqrt5 > 0, 11/5 - sqrt5 < 0",
   Q5(Fr(-11, 5), 1).sign() == 1 and Q5(Fr(-9, 4), 1).sign() == -1
   and Q5(Fr(9, 4), -1).sign() == 1 and Q5(Fr(11, 5), -1).sign() == -1)


# ------------------------------------------------------------ polynomials and rational functions
def p_trim(a):
    a = [Fr(x) for x in a]
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def p_add(a, b):
    n = max(len(a), len(b))
    return p_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                   for i in range(n)])


def p_scale(a, x):
    return p_trim([x * c for c in a])


def p_mul(a, b):
    if not a or not b:
        return ()
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return p_trim(out)


def p_divmod(a, b):
    a, q = list(a), [Fr(0)] * max(len(a) - len(b) + 1, 1)
    while len(p_trim(a)) >= len(b):
        a = list(p_trim(a))
        shift, f = len(a) - len(b), a[-1] / b[-1]
        q[shift] += f
        for i, y in enumerate(b):
            a[i + shift] -= f * y
    return p_trim(q), p_trim(a)


def p_gcd(a, b):
    while b:
        a, b = b, p_divmod(a, b)[1]
    return p_scale(a, 1 / a[-1])


def p_deriv(a):
    return p_trim([i * a[i] for i in range(1, len(a))])


def p_eval(a, x):
    acc = Q5(0) if isinstance(x, Q5) else Fr(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


class RF:
    """A rational function of T with rational coefficients, in lowest terms
    with a monic denominator, so that equality is equality of the forms."""

    def __init__(self, num, den=(1,)):
        num, den = p_trim(num), p_trim(den)
        if not den:
            raise ZeroDivisionError("zero denominator")
        if not num:
            self.num, self.den = (), (Fr(1),)
            return
        g = p_gcd(num, den)
        num, den = p_divmod(num, g)[0], p_divmod(den, g)[0]
        lead = den[-1]
        self.num, self.den = p_scale(num, 1 / lead), p_scale(den, 1 / lead)

    @staticmethod
    def of(x):
        return x if isinstance(x, RF) else RF((x,))

    def __add__(self, o):
        o = RF.of(o)
        return RF(p_add(p_mul(self.num, o.den), p_mul(o.num, self.den)), p_mul(self.den, o.den))

    __radd__ = __add__

    def __neg__(self):
        return RF(p_scale(self.num, -1), self.den)

    def __sub__(self, o):
        return self + (-RF.of(o))

    def __rsub__(self, o):
        return RF.of(o) - self

    def __mul__(self, o):
        o = RF.of(o)
        return RF(p_mul(self.num, o.num), p_mul(self.den, o.den))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = RF.of(o)
        return RF(p_mul(self.num, o.den), p_mul(self.den, o.num))

    def __rtruediv__(self, o):
        return RF.of(o) / self

    def __pow__(self, n):
        out = RF((1,))
        for _ in range(n):
            out = out * self
        return out

    def __eq__(self, o):
        o = RF.of(o)
        return self.num == o.num and self.den == o.den

    def is_zero(self):
        return self.num == ()

    def d_T(self):
        """quotient rule"""
        return RF(p_add(p_mul(p_deriv(self.num), self.den),
                        p_scale(p_mul(self.num, p_deriv(self.den)), -1)),
                  p_mul(self.den, self.den))

    def at(self, x):
        d = p_eval(self.den, x)
        if (d.sign() if isinstance(d, Q5) else (d > 0) - (d < 0)) == 0:
            raise ZeroDivisionError("pole")
        return p_eval(self.num, x) / d


T = RF((0, 1))
S = 2 * T / (1 + T ** 2)              # sin(sigma)
Co = (1 - T ** 2) / (1 + T ** 2)      # cos(sigma)
Ta = 2 * T / (1 - T ** 2)             # tan(sigma)


def d_sigma(f):
    """d/dsigma = (dT/dsigma) d/dT with dT/dsigma = (1 + T^2)/2."""
    return f.d_T() * (1 + T ** 2) / 2


def d_sigma_atan(u):
    """d/dsigma atan(u) = (du/dsigma) / (1 + u^2)."""
    return d_sigma(u) / (1 + u * u)


ok("parametrisation: sin^2 + cos^2 = 1 and tan = sin/cos as rational functions of T",
   S ** 2 + Co ** 2 == 1 and Ta == S / Co)
ok("derivative rule: d sin/dsigma = cos, d cos/dsigma = -sin, d tan/dsigma = 1 + tan^2",
   d_sigma(S) == Co and d_sigma(Co) == -S and d_sigma(Ta) == 1 + Ta ** 2)


def poly(*coeffs):
    """polynomial in s (or t) with coefficients from degree 0 up"""
    return p_trim(coeffs)


def subst(pol, x):
    """pol(x) for x a rational function or a number"""
    acc = RF((0,)) if isinstance(x, RF) else (Q5(0) if isinstance(x, Q5) else Fr(0))
    for c in reversed(pol):
        acc = acc * x + c
    return acc


# ---------------------------------------------------------------- 1. D0
def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), 0)


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def cross(x, y):
    return (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])


def det3(a, b, c):
    return dot(a, cross(b, c))


A, B, C, D = (2, 0, 1), (-2, 0, 1), (0, 2, -1), (0, -2, -1)   # sqrt5 D0
P = [A, B, C, D]
ok("vertices of sqrt5 D0 have squared norm 5, so D0 lies on the unit sphere",
   all(dot(x, x) == 5 for x in P))
ok("long edges AB, CD: squared length 16 (D0: 16/5, length 4/sqrt5), and AB is "
   "perpendicular to CD",
   dot(sub(A, B), sub(A, B)) == 16 and dot(sub(C, D), sub(C, D)) == 16
   and dot(sub(A, B), sub(C, D)) == 0)
ok("the four other edges: squared length 12 (D0: 12/5, length sqrt(12/5))",
   all(dot(sub(x, y), sub(x, y)) == 12 for x in (A, B) for y in (C, D)))


def dihedral_cos(p, q, x, y):
    """cos of the interior dihedral angle at the edge pq of the tetrahedron pqxy,
    returned as (numerator, squared denominator): cos = num / sqrt(den2)."""
    e = sub(q, p)
    n1, n2 = cross(e, sub(x, p)), cross(e, sub(y, p))
    return dot(n1, n2), dot(n1, n1) * dot(n2, n2)


long_edges = [(A, B, C, D), (C, D, A, B)]
short_edges = [(A, C, B, D), (A, D, B, C), (B, C, A, D), (B, D, A, C)]
ok("dihedral angle at both long edges has cosine 0",
   all(dihedral_cos(*e)[0] == 0 for e in long_edges))
ok("dihedral angle at the four other edges has cosine 1/2 (num > 0, 4 num^2 = den^2)",
   all(dihedral_cos(*e)[0] > 0 and 4 * dihedral_cos(*e)[0] ** 2 == dihedral_cos(*e)[1]
       for e in short_edges))
det_E = abs(det3(sub(B, A), sub(C, A), sub(D, A)))
ok("volume of sqrt5 D0 is |det|/6 = 32/6 = 16/3", det_E == 32)
faces = [(A, B, C, D), (A, B, D, C), (A, C, D, B), (B, C, D, A)]
cross_sq = [dot(cross(sub(q, p), sub(r, p)), cross(sub(q, p), sub(r, p))) for p, q, r, _ in faces]
ok("all four altitudes of sqrt5 D0 have square (6 vol)^2 / |2 area|^2 = 32^2 / 128 = 8 "
   "(D0: 8/5)", all(Fr(det_E ** 2, cs) == 8 for cs in cross_sq) and cross_sq == [128] * 4)

volD0 = Q5(Fr(16, 3)) / (SQRT5 * SQRT5 * SQRT5)
c = volD0 / 5
V = 6 * volD0
ok("vol(D0) = (16/3)/5^(3/2) = 16/(15 sqrt5) = (16/75) sqrt5",
   volD0 == Q5(16) / Q5(0, 15) == Q5(0, Fr(16, 75)))
ok("c = vol(D0)/5 = 16/(75 sqrt5)", c == Q5(16) / Q5(0, 75))
ok("V = 6 vol(D0) = 32/(5 sqrt5)", V == Q5(32) / Q5(0, 5))
# (4 pi/3)/V = 5 sqrt5 pi/24 is the statement (4/3)/V = 5 sqrt5/24 times pi.
ok("(4 pi/3)/V = 5 sqrt5 pi/24, i.e. (4/3)/V = (5/24) sqrt5", Q5(Fr(4, 3)) / V == Q5(0, Fr(5, 24)))
# The face area of D0 is |cross|/(2 * 5) = sqrt(128)/10, so area^2 = 128/100 = 32/25.
ok("altitude^2 of D0 = (3 vol(D0))^2 / area^2 = 9 (256/1125) / (32/25) = 8/5",
   volD0 * volD0 == Q5(Fr(256, 1125)) and 9 * Fr(256, 1125) / Fr(32, 25) == Fr(8, 5)
   and Fr(128, 4 * 25) == Fr(32, 25))

# ---------------------------------------------------------------- 2. derivatives
W = Fr(4, 3) * S ** 2 * Co                 # (4/3) sin^2 cos, the k-free part of phi_k
ATAN_PART = 4 * d_sigma_atan(Ta / 2)       # d/dsigma of 4 atan(tan(sigma)/2), the k-part of phi_k'
p = poly(0, 8, 0, -18, 0, 9)               # 9s^5 - 18s^3 + 8s, checked against its definition below
ok("d/dsigma [sin^2 cos] = s(2 - 3s^2)",
   d_sigma(S ** 2 * Co) == S * (2 - 3 * S ** 2))
ok("d/dsigma atan(tan(sigma)/2) = 2/(4 - 3s^2)",
   d_sigma_atan(Ta / 2) == 2 / (4 - 3 * S ** 2))


def phi_identity(factor):
    """(factor) phi_k' = (4/3) p(s) + 8k, checked for the part free of k and for
    the coefficient of k."""
    return (factor * d_sigma(W) == Fr(4, 3) * subst(p, S)
            and factor * ATAN_PART == RF((8,)))


ok("(4 - 3s^2) phi_k'(sigma) = (4/3) p(s) + 8k (k-free part and coefficient of k), so for "
   "k = c: (4 - 3s^2) phi'(sigma) = psi(s) = (4/3) s(2 - 3s^2)(4 - 3s^2) + 8c",
   phi_identity(4 - 3 * S ** 2))

# ---------------------------------------------------------------- 3. the sign of psi
s_poly = poly(0, 1)
ok("p(s) = s(2 - 3s^2)(4 - 3s^2) = 9s^5 - 18s^3 + 8s",
   p_mul(p_mul(s_poly, poly(2, 0, -3)), poly(4, 0, -3)) == p)
q = poly(8, -54, 45)
ok("p'(s) = q(s^2) with q(t) = 45t^2 - 54t + 8",
   p_deriv(p) == p_trim([q[0], 0, q[1], 0, q[2]]))


def q_negative_on(a, b):
    """q is convex (q'' = 90 > 0), so on [a, b] it is at most max(q(a), q(b))."""
    return p_deriv(p_deriv(q)) == (90,) and p_eval(q, a) < 0 and p_eval(q, b) < 0


ok("q(2/3) = -8 and q(1) = -1", p_eval(q, Fr(2, 3)) == -8 and p_eval(q, 1) == -1)
ok("q < 0 on [2/3, 1] (convexity and the endpoint values)", q_negative_on(Fr(2, 3), 1))
S0 = Q5(0, Fr(2, 5))                       # 2/sqrt5
ok("(2/sqrt5)^2 = 4/5 lies in (2/3, 1)", S0 * S0 == Q5(Fr(4, 5)) and Fr(2, 3) < Fr(4, 5) < 1
   and S0 == Q5(2) / SQRT5)


def psi_at(s0, coef):
    return Fr(4, 3) * p_eval(p, s0) + 8 * coef


ok("psi(2/sqrt5) = 0 exactly", psi_at(S0, c) == 0)
T0 = Q5(Fr(-1, 2), Fr(1, 2))               # tan(sigma/2) at tan(sigma) = 2
ok("at T0 = (sqrt5 - 1)/2: 0 < T0 < 1, tan(sigma) = 2, sin = 2/sqrt5, cos = 1/sqrt5",
   T0.sign() == 1 and (1 - T0).sign() == 1 and Ta.at(T0) == 2 and S.at(T0) == S0
   and Co.at(T0) == Q5(0, Fr(1, 5)))
# phi_c(atan 2) = (4/3) sin^2 cos + 4c atan(tan(sigma)/2) with tan(sigma)/2 = 1, and
# atan(1) = pi/4, so phi_c(atan 2) = (4/3)(4/5)(1/sqrt5) + c pi. The algebraic content
# is that the first term equals 5c.
ok("phi(atan 2) = (5 + pi) c exactly: (4/3) sin^2 cos = 5c at T0 and tan(sigma)/2 = 1 there",
   W.at(T0) == 5 * c and Ta.at(T0) / 2 == 1)
ok("(5 + pi) c = vol(D0) (1 + pi/5): 5c = vol(D0) and c = vol(D0)/5",
   5 * c == volD0 and c == volD0 / 5)
ok("c > 0, so psi > 0 where 2 - 3s^2 >= 0", c.sign() == 1)

# ---------------------------------------------------------------- 4. other coefficients
ok("p(1) = -1", p_eval(p, 1) == -1)
ok("p(s) + 1 = (1 - s)(1 + 9s(s+1)^2(1-s))",
   p_add(p, (1,)) == p_mul(poly(1, -1),
                          p_add((1,), p_mul(p_mul(poly(0, 9), p_mul(poly(1, 1), poly(1, 1))),
                                            poly(1, -1)))))
# As sigma -> pi/2 from below, T -> 1 from below. The term (4/3) sin^2 cos tends to its
# value at T = 1, which is 0. tan(sigma) = 2T/(1 - T^2) has numerator 2 and denominator
# 0 at T = 1, with 1 - T^2 > 0 for T < 1, so tan(sigma) -> +infinity and
# atan(tan(sigma)/2) -> pi/2. Hence phi_k -> 4k pi/2 = 2 pi k.
ok("lim_{sigma -> pi/2-} phi_k(sigma) = 2 pi k: (4/3) sin^2 cos vanishes at T = 1 and "
   "tan(sigma) = 2T/(1 - T^2), numerator 2 > 0 and denominator 0 at T = 1",
   W.at(Fr(1)) == 0 and Ta == RF((0, 2), (1, 0, -1))
   and p_eval((0, 2), 1) == 2 and p_eval((1, 0, -1), 1) == 0)
TCURVE_D = 4 * d_sigma_atan(Ta / 2)        # dt/dsigma for t = 4 atan(tan(sigma)/2)
ok("dt/dsigma = 8/(4 - 3s^2), which is positive since 4 - 3s^2 >= 1",
   TCURVE_D == 8 / (4 - 3 * S ** 2))
ok("dw/dt = p(s)/6 along the curve (dw/dsigma = (p(s)/6) dt/dsigma)",
   d_sigma(W) == subst(p, S) / 6 * TCURVE_D)
# At s^2 = 2/3: cos^2 = 1/3, tan^2 = 2, so w = (4/3)(2/3)(1/sqrt3) and t = 4 atan(1/sqrt2).
# Both w and 8/(9 sqrt3) are positive and their squares agree.
ok("at s^2 = 2/3: w = (4/3)(2/3)(1/sqrt3) = 8/(9 sqrt3) (equal positive squares 64/243)",
   (Fr(4, 3) * Fr(2, 3)) ** 2 / 3 == Fr(64, 243) == Fr(8, 9) ** 2 / 3)
# With theta = atan(1/sqrt2): cos(2 theta) = (1 - tan^2)/(1 + tan^2) = (1/2)/(3/2) = 1/3.
# Since 1/sqrt2 < 1 (squares 1/2 < 1), 0 < theta < pi/4 and 0 < 2 theta < pi/2, a range on
# which cos is injective, so 2 theta = arccos(1/3) and t = 4 theta = 2 arccos(1/3).
ok("at s^2 = 2/3: t = 4 atan(1/sqrt2) = 2 arccos(1/3) "
   "(cos(2 theta) = (1 - 1/2)/(1 + 1/2) = 1/3 with 0 < 2 theta < pi/2)",
   (1 - Fr(1, 2)) / (1 + Fr(1, 2)) == Fr(1, 3) and Fr(1, 2) < 1)

# ---------------------------------------------------------------- 5. the positive splitting
x4 = p_mul(p_mul(p_mul(poly(0, 1), poly(0, 1)), p_mul(poly(0, 1), poly(0, 1))),
           p_mul(p_mul(poly(1, -1), poly(1, -1)), p_mul(poly(1, -1), poly(1, -1))))
quot = poly(4, 0, -4, 0, 5, -4, 1)         # x^6 - 4x^5 + 5x^4 - 4x^2 + 4
ok("x^4 (1-x)^4 = (1 + x^2)(x^6 - 4x^5 + 5x^4 - 4x^2 + 4) - 4",
   x4 == p_add(p_mul(poly(1, 0, 1), quot), (-4,)))


def integral01(pol):
    return sum((a / (i + 1) for i, a in enumerate(pol)), Fr(0))


ok("integral over [0,1] of x^6 - 4x^5 + 5x^4 - 4x^2 + 4 is 22/7, so the integral of "
   "x^4 (1-x)^4/(1+x^2) is 22/7 - pi (the integral of 4/(1+x^2) is pi)",
   integral01(quot) == Fr(22, 7))
ok("integral over [0,1] of x^4 (1-x)^4 is 1/630, so 0 < 22/7 - pi < 1/630 and "
   "1979/630 < pi < 22/7", integral01(x4) == Fr(1, 630) and Fr(22, 7) - Fr(1, 630) == Fr(1979, 630))
PI_LO, PI_HI = Fr(1979, 630), Fr(22, 7)


def weights_positive(coef):
    """Decide whether 1/2 + coef (pi/2 - a) > 0 for all angles 0 < a < pi, i.e.
    whether 1/2 - coef pi/2 >= 0, using the rational bounds on pi. Returns None
    if the bounds do not decide."""
    if Fr(1, 2) - coef * PI_HI / 2 > 0:
        return True
    if Fr(1, 2) - coef * PI_LO / 2 < 0:
        return False
    return None


ok("1/2 - pi/10 > 1/2 - 22/70 = 13/70 > 0, so every weight 1/2 + (pi/2 - a)/5 is positive",
   Fr(1, 2) - PI_HI / 10 == Fr(13, 70) and weights_positive(Fr(1, 5)) is True)


# Linear forms in 1, pi and the angles, as dicts of rational coefficients.
def lin(**kw):
    return {key: Fr(v) for key, v in kw.items() if v != 0}


def lin_add(*forms):
    out = {}
    for f in forms:
        for key, v in f.items():
            out[key] = out.get(key, 0) + v
    return {key: v for key, v in out.items() if v != 0}


def weight(angle):
    """1/2 + (pi/2 - angle)/5 for an angle given as a linear form"""
    return lin_add(lin(one=Fr(1, 2), pi=Fr(1, 10)), {key: -v / 5 for key, v in angle.items()})


a4 = lin_add(lin(pi=2), lin(a1=-1, a2=-1, a3=-1))     # a4 = 2 pi - a1 - a2 - a3
ok("four weights with a_1 + ... + a_4 = 2 pi add up to 2",
   lin_add(weight(lin(a1=1)), weight(lin(a2=1)), weight(lin(a3=1)), weight(a4)) == lin(one=2))
ok("the two weights of a tetrahedron add up to 1 + (pi - alpha - alpha')/5",
   lin_add(weight(lin(al=1)), weight(lin(alp=1)))
   == lin(one=1, pi=Fr(1, 5), al=Fr(-1, 5), alp=Fr(-1, 5)))

# ---------------------------------------------------------------- 6. the coefficient is forced
X1, X2 = (S, RF((0,)), Co), (-S, RF((0,)), Co)
Y1, Y2 = (RF((0,)), S, -Co), (RF((0,)), -S, -Co)
det_sigma = det3(sub(X2, X1), sub(Y1, X1), sub(Y2, X1))
ok("disphenoid: det(X2 - X1, Y1 - X1, Y2 - X1) = 8 sin^2 cos > 0, so vol = (4/3) sin^2 cos",
   det_sigma == 8 * S ** 2 * Co)
vol_sigma = det_sigma / 6


def dihedral_cos_rf(pp, qq, xx, yy):
    e = sub(qq, pp)
    n1, n2 = cross(e, sub(xx, pp)), cross(e, sub(yy, pp))
    return dot(n1, n2), dot(n1, n1), dot(n2, n2)


num1, sq11, sq12 = dihedral_cos_rf(X1, X2, Y1, Y2)
num2, sq21, sq22 = dihedral_cos_rf(Y1, Y2, X1, X2)
ok("disphenoid: at each of the two horizontal edges the two normals have "
   "equal squared norms, so cos(alpha) = n1.n2/|n1|^2",
   sq11 == sq12 and sq21 == sq22)
cos_a, cos_ap = num1 / sq11, num2 / sq21
ok("disphenoid: cos(alpha) = cos(alpha') = (4 - tan^2)/(4 + tan^2), which is 0 at tan = 2",
   cos_a == (4 - Ta ** 2) / (4 + Ta ** 2) and cos_ap == cos_a and cos_a.at(T0) == 0)
# cos(2 atan(y)) = (1 - y^2)/(1 + y^2). Both alpha and 2 atan(tan(sigma)/2) lie in
# (0, pi), where cos is injective, so equal cosines give equal angles.
half = Ta / 2
ok("disphenoid: alpha = alpha' = 2 atan(tan(sigma)/2), so vol(D(sigma)) + k (alpha + alpha') "
   "= phi_k(sigma) for every k",
   (1 - half ** 2) / (1 + half ** 2) == cos_a and cos_ap == cos_a and vol_sigma == W)
# phi_k'(sigma) at T0 is d_sigma(W)(T0) + k ATAN_PART(T0).
PHI_FREE, PHI_K = d_sigma(W).at(T0), ATAN_PART.at(T0)


def stationary_at_D0(kval):
    return PHI_FREE + PHI_K * Q5.of(kval) == 0


ok("phi_k'(sigma) at tan(sigma) = 2 equals 5 (k - c) exactly "
   "(coefficient of k: 5, k-free part: -5c = -16/(15 sqrt5))",
   PHI_K == 5 and PHI_FREE == -5 * c and PHI_FREE == Q5(-16) / Q5(0, 15))
# At T0 one has cos(alpha) = 0 and alpha in (0, pi), so sin(alpha) = 1 and
# d alpha/dsigma = -(d cos(alpha)/dsigma) / sin(alpha) = -(d cos(alpha)/dsigma).
DF_FREE = d_sigma(vol_sigma).at(T0)
DF_K = -(d_sigma(cos_a).at(T0) + d_sigma(cos_ap).at(T0))
ok("the derivative of vol + k (alpha + alpha') computed from the coordinates of D(sigma) "
   "has the same value at tan(sigma) = 2: 5 (k - c) = 8 (k - c)/(4 - 12/5)",
   DF_FREE == PHI_FREE and DF_K == PHI_K and Fr(8) / (4 - Fr(12, 5)) == 5)
ok("so phi_k'(atan 2) vanishes for k = c", stationary_at_D0(c))

# ---------------------------------------------------------------- controls
k_hi, k_lo = volD0 * Fr(10, 49), volD0 * Fr(10, 51)
detected("phi_k is stationary at D0 for k = vol(D0)/4.9", stationary_at_D0(k_hi))
detected("phi_k is stationary at D0 for k = vol(D0)/5.1", stationary_at_D0(k_lo))
ok("for k = vol(D0)/4.9, phi_k'(atan 2) = 5 vol(D0)(10/49 - 1/5) > 0 and for vol(D0)/5.1 it "
   "is 5 vol(D0)(10/51 - 1/5) < 0, so these coefficients fail on opposite sides of D0",
   PHI_FREE + PHI_K * k_hi == 5 * volD0 * (Fr(10, 49) - Fr(1, 5))
   and PHI_FREE + PHI_K * k_lo == 5 * volD0 * (Fr(10, 51) - Fr(1, 5))
   and (PHI_FREE + PHI_K * k_hi).sign() == 1 and (PHI_FREE + PHI_K * k_lo).sign() == -1)
detected("psi with c replaced by vol(D0)/4.9 vanishes at 2/sqrt5", psi_at(S0, k_hi) == 0)
detected("(4 - 2s^2) phi'(sigma) = psi(s)", phi_identity(4 - 2 * S ** 2))
detected("q < 0 on [1/10, 1]", q_negative_on(Fr(1, 10), 1))
detected("the weights 1/2 + (3/5)(pi/2 - a) are positive for 0 < a < pi",
         weights_positive(Fr(3, 5)))

print("%s: all %d checks passed, %d controls detected" % (NAME, CHECKS, CONTROLS))
