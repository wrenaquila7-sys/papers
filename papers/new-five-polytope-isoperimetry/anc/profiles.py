"""Interval certificate for ten rank-five scores. Run with Python 3 and python-flint 0.9.
The parameter expansion, coefficient bounds and geometric inequalities are in the accompanying paper.
"""

import sys
from math import factorial

from flint import arb as R
from flint import arb_poly as Poly
from flint import ctx, fmpq, fmpq_poly

if not __debug__:
    raise RuntimeError("Enable assertions")
ctx.prec = 512


def rat(a, b):
    return R(a) / b


def noise(t):
    return R(0, t.abs_upper())


def pos(*xs):
    for x in xs:
        assert x > 0, x


pi = R.pi()
b = rat(8, 5)
lo = rat(2, 5)
a = [rat(2 * i, i + 1) for i in range(5)]
h = [rat(2, 4 - i) for i in range(4)]
r = [0, 0, rat(3, 2), rat(2, 3), rat(5, 12)]


def q(y):
    return (1 - y / 2).sqrt()


qb = q(b)
J = pi**2 / 12
beta = pi**2 / 8
N = 890
K = 260
# t in [0,16]. The k=0 kernel retains every term k>=K.
tail_mass = R(80) ** K / factorial(K) / (1 - rat(80, K + 1))
pos(1 - tail_mass * 10**21, 64**2 - 5**5)
# On |X|<=4/5 take w<=2, |c|<100 and |F|<500.
# |1/q|<=sqrt(10)<4, |L|<=2*4^5, |1/y|<=5.
R0 = rat(77, 100)
M = 10**12
m = R(4) * (500 * 25 + 4 * (2 * 4**5 + 100))
w = R(0)
pos(
    4 - R(10).sqrt(),
    M - m,
    50 - (5 + R(100 + 50 * pi) / 8) / J,
    250 - 16 * (100 + 50 * pi) / (8 * 5 * beta),
)
for i in (1, 2, 3):
    m, w = 4 * m, 4 * (w + 100 * a[i] * m)
    pos(M - m, M - w)
assert 80 - 3 == 77 and 5 * 16 == 80 and 32 == 2 * 16
assert K == 260 and N == 890
pos(1 - lo, b - 1, R0 - rat(3, 5), 1 - rat(80, K + 1))
assert (1 - lo - rat(3, 5)).contains(0) and (b - 1 - rat(3, 5)).contains(0)
for i in (1, 2, 3):
    pos(R0 - (a[i] - 1))
# For |X|<=.8 and t in [0,1], 2 Re(1-ty/2) >= 1/5.
assert 2 * 5 - 9 == 1
pos(2 - rat(9, 5), 1 - rat(4, 5), 1 - tail_mass, rat(1, 10) - rat(1, 16))
assert (2 - rat(9, 5) - rat(1, 5)).contains(0)
assert (1 - rat(4, 5) - rat(1, 5)).contains(0)
assert (3 - 5 * lo / a[2] ** 2 - rat(15, 8)).contains(0)
assert (a[4] - b).contains(0) and (h[2] - 1).contains(0)
for i in (2, 3, 4):
    assert (r[i] - rat(i + 1, i * (i - 1))).contains(0)

omitted = noise(M / R0 ** (N + 1))


def tail(j):
    n = N + 1
    eta = rat(3, 5) / R0
    pos(rat(4, 5) - eta * (n + 1) / (n + 1 - j))
    return noise(5 * M * eta**n * n**j / rat(3, 5) ** j)


tails = [tail(j) for j in range(3)]


# Moment recurrence for the cube integrals.
def moments(dim, p):
    base = 1 - rat(p, 5)
    if not dim:
        return [base**i for i in range(K + 1)]
    g = moments(dim - 1, p + 1)
    f = [R(1)]
    for k in range(1, K + 1):
        f.append((dim * g[k] + 2 * k * base * f[-1]) / (2 * k + dim))
    return f


vol = moments(5, 0)
dvol = [
    rat(-25, 1) * (y - z) / (k + 1)
    for k, (y, z) in enumerate(zip(moments(3, 0)[1:], moments(3, 2)[1:]))
]


def exact_moments():
    # Independently compute all the constants by coefficient extraction
    # from exp((1-p/5)x) times (integral exp(-xt^2/5) dt)^d.
    poly = fmpq_poly(
        [fmpq((-1) ** j, 5**j * (2 * j + 1) * factorial(j)) for j in range(K + 1)]
    )

    def seq(d, p):
        E = fmpq_poly([fmpq((5 - p) ** j, 5**j * factorial(j)) for j in range(K + 1)])
        for i in range(d):
            E = (E * poly).truncate(K + 1)
        return [E[j] * factorial(j) for j in range(K + 1)]

    v, u, w = seq(5, 0), seq(3, 0), seq(3, 2)
    for j in range(K):
        H = -25 * (u[j + 1] - w[j + 1]) / (j + 1)
        assert vol[j].contains(v[j]) and dvol[j].contains(H)
        assert 0 < v[j] <= 1 and -10 <= H < 0
        assert not vol[j].contains(v[j + 1]) and not dvol[j].contains(H / 2)
    print("PASS independent rational moments for all 260 profiles")


def radial(y, k):
    Q = 1 / q(y)
    f = R(1)
    base = 1 - Q**2 / 5
    g = R(1)
    for j in range(1, k + 1):
        g *= base
        f = (5 * g + 2 * j * f) / (2 * j + 5)
    return f * Q**5


def constants(k, perturb=True):
    V = vol[k]
    H = dvol[k]
    Z = (-100 * V - 5 * pi * H) / 8
    c = -(5 * V + Z) / J
    F = 16 * Z / (5 * beta)
    assert (5 * V + c * J + 5 * beta * F / 16).contains(0)
    assert (5 * H - 20 / pi * c * J - 12 / pi * 5 * beta * F / 16).contains(0)
    if perturb and k == 0:
        c += noise(50 * tail_mass)
        F += noise(250 * tail_mass)
    pos(-c, F, 100 + c, 500 - F)
    return c, F


def coeff_q():
    f = [R(2).sqrt()]
    for j in range(N):
        f.append(f[-1] * (2 * j + 1) / (2 * j + 2))
    return Poly(f)


Q = coeff_q()


def phi(k, c, F):
    q1 = q(R(1))
    m0, m1 = radial(R(0), k), radial(R(1), k)

    def f(j):
        return (rat(4, 5) ** (k + j) - rat(3, 5) ** (k + j)) / (k + j)

    I = rat(5, 2) * (rat(14, 3) * f(1) - 5 * f(2))
    p = (
        F
        + 16
        * (
            (rat(2, 3) - q1 + q1**3 / 3) * c
            + rat(2, 3) * m0
            - (q1 - q1**3 / 3) * m1
            + 5 * I
        )
    ) / q1
    # Build Taylor coefficients of L'(y), avoiding cancellation by extra precision.
    with ctx.workprec(3800):
        d = [5 * R(2).sqrt() * 2 * rat(3, 5) ** k]
        for j in range(N):
            d.append(
                ((16 * j + 21 - 4 * k) * d[j] - (10 * j + 25) * (d[j - 1] if j else 0))
                / (6 * (j + 1))
            )
    u = [m1 + c] + [d[j] / (j + 1) for j in range(N)]
    P = [p]
    for j in range(N):
        P.append(
            (8 * u[j] - 3 * P[j] + (2 * j + 3) * (P[j - 1] if j else 0)) / (2 * (j + 1))
        )
    # The above uses unperturbed coefficients. At k=0 add the tail by
    # Cauchy instead, enclosing the entire perturbation incl. c,F.
    if k == 0:
        m = R(4) * (250 * 25 + 4 * (4**5 + 50))
        return Poly([v + noise(tail_mass * m / rat(4, 5) ** j) for j, v in enumerate(P)])
    return Poly(P)


def solve(i, f):
    v = [None] * (N + 1) + [omitted]
    for j in range(N, -1, -1):
        v[j] = (f[j] + h[i] * (a[i] - 1) * (j + 1) * v[j + 1]) / (1 + j * h[i])
    return Poly(v)


def table(k, c, F):
    P = [phi(k, c, F)]
    W = [Poly([])]
    for i in range(1, 4):
        U, H = (
            (P[0], W[0])
            if i == 1
            else ((Q * P[-1]).truncate(N + 1), (Q * W[-1]).truncate(N + 1))
        )
        A = solve(i, U)
        B = solve(i, H + A.derivative() * (h[i] * a[i]))
        P.append(A.truncate(N + 1))
        W.append(B.truncate(N + 1))
    return P, W


def subdivide(test, left, right, depth=0):
    status = test(left.union(right))
    if status == "ok":
        return 1
    if depth >= 20:
        raise AssertionError((status, left, right))
    mid = (left + right) / 2
    return subdivide(test, left, mid, depth + 1) + subdivide(test, mid, right, depth + 1)


def certify(k):
    c, _ = constants(k)
    P, W = table(k, *constants(k, False))
    K1 = R(1 if k == 0 and "--affine" not in sys.argv else 0)

    def pair(y):
        return ([f(y - 1) + tails[0] for f in P], [f(y - 1) + tails[0] for f in W])

    def rhs(y):
        return radial(y, k) + c + (noise(64 * tail_mass) if not k else 0)

    A, B = pair(lo)
    pos(
        A[0] * q(lo) ** 2 - rhs(lo), q(lo) * A[0] - A[1] + B[1] - K1, 3 - 5 * lo / a[2] ** 2
    )
    for i in (1, 2, 3):
        pos(A[i], -B[i], 1 - lo / a[i])
    for i in (2, 3):
        for s in (R(0), lo / a[i]):
            pos(A[i - 1] + (s - 1) * B[i - 1] - A[i] - (s - 1) * B[i])
    A, B = pair(b)
    Ap = P[3].derivative()(b - 1) + tails[1]
    Bp = W[3].derivative()(b - 1) + tails[1]
    assert A[3].contains(0) and (b * Ap + B[3]).contains(0)
    g = -b * Bp / B[3] - 1
    pos(A[0], rhs(b) - A[0] * qb**2, g, -B[3], Ap, Bp)
    # Verify the continuation against its left derivative, including
    # both coefficients of the affine field in v.
    assert ((g + 1) * B[3] + b * Bp).contains(0)
    for v in (0, 1):
        J3 = A[3] + (v - 1) * B[3]
        err = (-(g * J3 + v * B[3]) / b - Ap - (v - 1) * Bp) / Bp
        assert err.contains(0) and abs(err) < rat(1, 10**6), (k, v, err)

    def high(x):
        v = b * x
        T = A[1] + (v - 1) * B[1] + K1 * (v - 1) ** 2
        if not A[0] > T - h[1] * (1 - x) * (g * T + v * (B[1] + 2 * K1 * (v - 1))):
            return "high 1"
        v = b * x / a[2]
        T = A[2] + (v - 1) * B[2]
        for u in (R(0), b * (1 - x)):
            L = (
                A[1]
                + (v - 1 - r[2] * u) * B[1]
                + K1 * ((v - 1) ** 2 + u * (3 - 5 * v / a[2]))
            ) / qb
            for y in (b, R(2)):
                w = 1 - y / 2
                U = (w * T - (1 - x - u / b) * ((w * g + y / 4) * T + w * v * B[2])) / qb**2
                if not L > U:
                    return "high 2"
        return "ok"

    nh = subdivide(high, R(0), R(1))

    def block(left, right, center):
        def move(f):
            if center == 0:
                return f
            return f(Poly([center, 1]))

        ps = [move(f) for f in P[1:]]
        ws = [move(f) for f in W[1:]]
        db = [f.derivative() for f in ws]
        aa = ps[-1].derivative().derivative()

        def mid(y):
            x = y - 1 - center
            D = [R(0)] + [p(x) + tails[1] for p in db]
            if not h[1] * D[1] > K1:
                return "B1"
            if not D[2] > 0:
                return "B2"
            if not D[3] > 0:
                return "B3"
            if not aa(x) + tails[2] > 0:
                return "A3"
            A = [R(0)] + [p(x) + tails[0] for p in ps]
            B = [R(0)] + [p(x) + tails[0] for p in ws]
            if not B[3] < 0:
                return "B3neg"

            def E(i):
                return (A[i - 1] - (1 + r[i] * y) * B[i - 1]) / q(y) - A[i] + B[i]

            if not E(3) > 0:
                return "E3"
            L = E(2) + K1 * (1 + 3 * y) / q(y)
            if not L > 0:
                return "E2"
            if not k:
                w = y / a[2]
                T = a[2] * D[2] * (w - 1) ** 2
                H = (E(2) + T) / 2 + K1 * ((1 - w) + y / 2 * (3 - 5 * w / a[2])) / q(y)
                U = T + K1 * (w - 1) ** 2 / q(y)
                if not (H > 0 or (U > 0 and L * U > H**2)):
                    return "Bernstein"
            return "ok"

        return subdivide(mid, left, right)

    nm = block(lo, R(1), R(0)) + block(R(1), b, rat(3, 10))
    return nm, nh


if __name__ == "__main__":
    exact_moments()
    js = [int(n) for n in sys.argv[1:] if n.isdigit()] or range(K)
    middle = upper = 0
    for k in js:
        m, n = certify(k)
        middle += m
        upper += n
        if k in (0, 1, 259) or k % 25 == 0:
            print("k", k, "middle", m, "upper", n, flush=True)
    if len(js) == K:
        assert list(js) == list(range(K)) and (middle, upper) == (26237, 2675)
        assert middle + upper == 28912
    print("PASS", len(js), "kernels", middle, "middle and", upper, "upper intervals")
