"""Exact algebra alongside the interval test. Requires SymPy."""

from functools import lru_cache
from math import comb, prod

from sympy import (
    Matrix,
    binomial,
    cancel,
    diff,
    expand,
    eye,
    integrate,
    ones,
    simplify,
    sqrt,
    symbols,
)
from sympy import Rational as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def zero(x):
    assert not cancel(x), x


x, y, z = symbols("x y z")
T = (x, y, z)
s = (x + y + z) / 3
den = 2 * (x * y + y * z + z * x) - x * x - y * y - z * z
lam = [u * (3 * s - 2 * u) / den for u in T]
e = 4 * x * y * z / den - Q(4, 3) * s
zero(sum(lam) - 1)
rho = symbols("rho")
zero(sum(v * u for v, u in zip(lam, T)) - s + Q(3, 2) * e)
zero(
    sum(v * (rho * u - 1) ** 2 for v, u in zip(lam, T))
    - (
        (rho * s - 1) ** 2
        + rho * e * (3 - Q(15, 4) * rho * s)
        + rho**2 * sum((u - s) ** 2 for u in T) / 2
    )
)
t, q, c, F = symbols("t q c F")
Y = 2 * (1 - q * q)
C = 16 * (Q(2, 3) - q + q**3 / 3) / Y**2
G = q ** (-4) + c * C + F / Y**2
zero(q * (G - Y * diff(G, q) / (8 * q)) - q ** (-5) - c)
a = Q(4, 3)
w = y / a
E, D = symbols("E D")
U = E * (1 - x) + D * x + (1 - w * x) ** 2 + y * (1 - x) * (3 - 5 * w * x / a)
zero(
    U
    - (E + 1 + 3 * y) * (1 - x) ** 2
    - 2 * x * (1 - x) * ((E + D) / 2 + 1 - w + y * (3 - 5 * w / a) / 2)
    - (D + (1 - w) ** 2) * x * x
)
A, B, Ap, Bp, H, k, h, r = symbols("A B Ap Bp H k h r")
s, e, a = symbols("s e a")
U = A + h * (y - a) * Ap
W = B + h * (y - a) * Bp - h * a * Ap
zero(
    U
    + (s - 1 - r * e) * W
    - A
    - (s - 1) * B
    - h * (y - a * s - e) * (Ap + (s - 1) * Bp)
    - h * a * Bp * (s - 1) ** 2
    - e * (h * (Ap + (s - 1) * Bp) - r * W)
)
b, g = symbols("b g")
v = b * s / y
for J in (A + B * (v - 1), A + B * (v - 1) + k * (v - 1) ** 2):
    Jv = J.subs(s, t * y / b)
    # Differentiate the power as a separate variable with y * R' = -g * R.
    R = symbols("R")
    logarithmic = y * diff(R * J, y) - g * R * diff(R * J, R)
    zero(logarithmic + R * (g * J + v * diff(Jv, t).subs(t, v)))
    zero(
        y * (q * q * diff(J, y) - J / 4)
        - g * q * q * J
        + ((q * q * g + y / 4) * J + q * q * v * diff(Jv, t).subs(t, v))
    )
g = -b * Bp / B - 1
zero(-(g * (v - 1) * B + v * B) / b - (-B / b + (v - 1) * Bp))
# The regular-sector constants and derivatives independently of pi rounding.
p = symbols("pi")
J = p**2 / 12
beta = p**2 / 8
z = 25 * (p - 2) / 4
c = -12 * (5 + z) / p**2
F = 160 * (p - 2) / p**2
zero(5 + c * J + 5 * beta * F / 16)
zero(-50 - 20 * c * J / p - 12 * 5 * beta * F / (16 * p))
zero(32 * J * c + 10 * beta * F + 5 * 32)
zero(beta * F / 5 - 4 * (p - 2))
# Generic i-simplex. Sum of normalized squared edges deleted at a
# circumcentric barycentric combination equals (i+1)(a_i*s+e)/2.
i = symbols("i")
zero(
    (i * (i + 1) * s / 2 - (i + 1) * (2 * i * s / (i + 1) + e) / 2) / (i * (i - 1) / 2)
    - s
    + (i + 1) * e / (i * (i - 1))
)
print("PASS algebra")

# Coefficients and direct integration for small degrees.
x, y, z, c, F, k, j, q = symbols("x y z c F k j q")


def exact(a):
    assert simplify(a) == 0, a


# Differential identities for the coefficient recurrences.
u, v = symbols("u v")
exact(
    (1 - y / 2) * (u + y * v / 2)
    - y * u / 8
    - ((3 - 5 * (y - 1)) * u + 2 * (1 - (y - 1) ** 2) * v) / 8
)
exact(
    (1 - x) * (1 - Q(5, 3) * x) * ((k + Q(7, 2)) / (1 - x) - k / (Q(3, 5) - x))
    - (Q(7, 2) - 2 * k / 3 - Q(35, 6) * x)
)
exact((Q(8, 3) * j + Q(7, 2) - 2 * k / 3) - (16 * j + 21 - 4 * k) / 6)
exact((-Q(5, 3) * (j - 1) - Q(35, 6)) + (10 * j + 25) / 6)
exact(2 * (j - 1) + 5 - (2 * j + 3))
# Derivative of the cube integrand and the symmetric angular fit.
V, H, t = symbols("V H t")
Z = (-100 * V - 5 * t * H) / 8
exact(5 * H + 20 * (5 * V + Z) / t - 12 * Z / t)
exact(5 * V - (5 * V + Z) + Z)
# Direct integration of all monomials for powers through 5, without using the
# divergence recurrence or the formula for H.
coords = symbols("x1:6")


@lru_cache(None)
def mass(expr):
    z = expand(expr).as_coefficients_dict()
    return sum(
        c * prod(1 / (1 + p.as_powers_dict().get(t, Q(0))) for t in coords)
        for p, c in z.items()
    )


@lru_cache(None)
def M(d, p, n):
    if not d:
        return (1 - Q(p, 5)) ** n
    if not n:
        return Q(1)
    return (d * M(d - 1, p + 1, n) + 2 * n * (1 - Q(p, 5)) * M(d, p, n - 1)) / (d + 2 * n)


P = 1 - sum(v * v for v in coords) / 5
face = P.subs(coords[-1], 1)
for n in range(6):
    exact(M(5, 0, n) - mass(P**n))
    face_loss = -20 * mass(coords[0] * face**n)
    inside = -4 * n * mass(coords[0] * coords[-1] * P ** (n - 1)) if n else 0
    exact(face_loss + inside + Q(25, n + 1) * (M(3, 0, n + 1) - M(3, 2, n + 1)))
    L = lambda y, n=n: (
        5
        * sum(
            binomial(n, i)
            * (-Q(1, 5)) ** i
            * (1 - y / 2) ** (-Q(5 + 2 * i, 2))
            / (5 + 2 * i)
            for i in range(n + 1)
        )
    )
    I = integrate((x**3 - x / 3) * (1 - x**2 / 5) ** n, (x, 1, sqrt(2)))
    f = lambda j, n=n: ((Q(4, 5)) ** (n + j) - (Q(3, 5)) ** (n + j)) / (n + j)
    exact(I - Q(5, 2) * (Q(14, 3) * f(1) - 5 * f(2)))
    # Directly integrate in the cosine, and differentiate L'.
    exact(
        diff(L(y), y)
        - Q(5, 4) * (1 - y / 2) ** (-Q(7, 2)) * (1 - Q(1, 5) / (1 - y / 2)) ** n
    )
    Lq = 5 * sum(
        binomial(n, i) * (-Q(1, 5)) ** i * q ** (-5 - 2 * i) / (5 + 2 * i)
        for i in range(n + 1)
    )
    q1 = 1 / sqrt(2)
    exact(
        integrate((1 - q * q) * Lq, (q, q1, 1))
        - (Q(2, 3) * L(Q(0)) - (q1 - q1**3 / 3) * L(Q(1)) + 5 * I)
    )
print("PASS coefficient algebra, direct degree 0..5 identities")
# Angular comparison in the cap section.
delta, w = symbols("delta w")
r = (1 - 3 * delta) / 4
exact(3 + 6 * r - 9 * (1 - delta) / 2)
uw = (w - delta) / (1 - w)
exact(diff(uw, w) ** 2 / (1 - uw**2) - (1 - delta) / ((1 - w) ** 2 * (1 + delta - 2 * w)))
base = (1 + delta) / (delta * (5 - 3 * delta))
exact((delta + r) / ((1 + r) * delta) - base)
exact((1 - 2 * x) * (1 - x) * (1 - x * x) - (1 - 3 * x) - x**2 * (1 + 3 * x - 2 * x * x))
exact(diff(base, delta) * (delta * (5 - 3 * delta)) ** 2 + 5 - 6 * delta - 3 * delta**2)
assert 5 - 6 * Q(1, 3) - 3 * Q(1, 3) ** 2 > 0
assert base.subs(delta, Q(1, 3)) == 1
v = base.subs(delta, Q(1, 21))
assert v == Q(77, 17) and v**5 > 40**2 and v > Q(3, 2) ** 2
assert 3 / (1 + Q(1, 4)) > 2
print("PASS angular identities and constants")

# Tangent volume, cap marginal and the equal-area comparison.
Fcap = (2 - 3 * x + x**3) / 4
exact(-diff(Fcap, x) - Q(3, 4) * (1 - x * x))
exact(Fcap.subs(x, 0) - Q(1, 2))
exact(Fcap.subs(x, 1))
exact(diff((x**-2 - 1) ** 2 / 10, x) + Q(2, 5) * (1 - x * x) * x**-5)

# Edge flux, mean of the deleted squared lengths and the excision constant.

for i in range(4):
    assert (i + 1) * comb(4, i + 1) == (4 - i) * comb(4, i)
exact(2 * t**2 / (4 * 2**2) - t**2 / 8)
exact(32 * t**2 / 12 - 8 * t**2 / 3)
assert 32 * 5 == 16 * 10
exact(4 * q * (x - q * q) - 2 * q * (2 * (1 - q * q) - 2 * (1 - x)))
exact(-2 * comb(5, 2) / t + 20 / t)
exact(-2 * comb(4, 2) / t + 12 / t)
exact(diff(x / (1 + x), x).subs(x, 0) - 1)
# Moment and radial recurrences at the integrand level.
p, d, k = symbols("p d k")
base = 1 - (p + x) / 5
exact(d * base - 2 * k * x / 5 - ((d + 2 * k) * base - 2 * k * (1 - p / 5)))
base = 1 - q * q * x * x / 5
exact(5 * base - 2 * k * q * q * x * x / 5 - ((5 + 2 * k) * base - 2 * k))
# In the analytic disk, |z-r|^2-|z|^2 is nonpositive for 0<=r<=2 Re z.
r = symbols("r")
exact((x - r) ** 2 + y * y - x * x - y * y - r * (r - 2 * x))

# The two Gram inequalities, the slack polynomial and the local deficit.
m, h, U, b = symbols("m h U b")
poly = p + h * x + (h - p) * x**2
exact(poly - (1 + x) * (p + (h - p) * x))
exact(m * (m - 1) * p / 2 - m * h / 2 + m * (h - p) / 2 - m * (m - 2) * p / 2)
exact(p + h * (x + 7 * x * x) - poly - (6 * h + p) * x * x)
exact(1 - (-1 + x) ** 2 - x * (2 - x))
exact((1 + x) ** 2 * (1 - x) - 1 - x * (1 - x - x * x))
exact(
    (x * x - 2 * r * x * y + y * y) / (2 * (1 - r * r))
    - (x + y) ** 2 / (4 * (1 + r))
    - (x - y) ** 2 / (4 * (1 - r))
)
# Conditional mean of the two fixed coordinates, and triple comparison.

M = Matrix([[1, r], [r, 1]])
assert (M * Matrix([z, z]) - (1 + r) * Matrix([z, z])).applyfunc(simplify) == Matrix([0, 0])
T = (1 - r) * eye(3) + r * ones(3)
exact(T.det() - (1 - r) ** 2 * (1 + 2 * r))
for val in T * ones(3, 1) - (1 + 2 * r) * ones(3, 1):
    exact(val)
exact(x * y - y * y - x * x / 4 + (y - x / 2) ** 2)
# Reflection and scaled arguments at the terminal level.
exact((x + y) ** 2 - (-x + y) ** 2 - 4 * x * y)
exact((y / b - 1 - r * x - x / b) - (y / b - 1 - (1 / b + r) * x))
print("PASS geometric and probability identities")

# Endpoints and affinity of the middle expression, separately from
# the computation of its coefficients.
A, B, Ap, Bp, e, s, a, h, r = symbols("A B Ap Bp e s a h r")
U = A + h * (y - a) * Ap
W = B + h * (y - a) * Bp - h * a * Ap
edge = h * a * Bp * (s - 1) ** 2 + e * (h * (Ap + (s - 1) * Bp) - r * W)
corner = edge.subs(e, y - a * s).subs(s, y * x / a)
exact(corner - (1 - x) * (U - (1 + r * y) * W - A + B) - x * h * a * Bp * (y / a - 1) ** 2)
exact(3 - 5 * Q(2, 5) / Q(4, 3) ** 2 - Q(15, 8))
# Terminal tangent inequality after the contact substitution.
exact((y / b - 1) * (B - A) - ((y / b - 1) * B - (y - b) * A / b))
# A separate derivation of the contact constants from the two equations.
Z = (-100 * V - 5 * t * H) / 8
beta = t**2 / 8
J = t**2 / 12
c = -(5 * V + Z) / J
F = 16 * Z / (5 * beta)
exact(5 * 32 * V + 8 * t**2 * c / 3 + 10 * beta * F)
exact(5 * H - 20 * c * J / t - 12 * 5 * beta * F / (16 * t))
# Regular simplex sector, all norms and the derivative in the sector parameter.
p = symbols("p")
for m in (4, 5):
    exact(diff((1 - p) ** (m - 1) * (1 + (m - 1) * p), p).subs(p, 0))
exact(2 * (1 - (1 + 4 * p) / 5) - Q(8, 5) * (1 - p))
exact((p - p**2) / (1 - p**2) - p / (1 + p))
# Clipped Gaussian profiles. The two analytic parameters meet at q(b)^2=1/5.
exact(1 - Q(8, 5) / 2 - Q(1, 5))
exact((Q(5, 4) * 2 ** Q(7, 2)) - 10 * sqrt(2))
exact(Q(2, 3) - 1 + Q(1, 3))
# Scalar Bonferroni bounds for every integer multiplicity N>=1.
N = symbols("N")
pair_loss = N * (N - 1) / 2 - (N - 1)
exact(pair_loss - (N - 1) * (N - 2) / 2)
exact(N * (N - 1) * (N - 2) / 6 - pair_loss - (N - 1) * (N - 2) * (N - 3) / 6)
# Near-pair regression at a positive threshold.
exact((1 - x**2) ** (-1) * (1 - x) - 1 / (1 + x))
exact(1 - (-1 + x) ** 2 - 2 * x + x**2)
exact(1 / (1 - x) - 1 - x / (1 - x))
exact((1 + x) ** 2 * (1 - x) - 1 - x * (1 - x - x * x))
exact(-x / (1 - x) + x + x * x / (1 - x))
exact(2 * (1 - x) ** 2 - 1 - ((1 - x) ** 2 - (1 - (1 - x) ** 2)))
# Plackett exponent and error integration on the sign-split pairs.
exact(-(z**2) / (1 + x) + z**2 - z**2 * x / (1 + x))
exact(7 * x**2 * (p - y) + x * (p - y) - (p * x - y * x + 7 * (p - y) * x**2))
exact(7 * x**2 * (p + y) + x * (p + y) - (p * x + y * x + 7 * (p + y) * x**2))
print("PASS sector, endpoint and deficit algebra")
