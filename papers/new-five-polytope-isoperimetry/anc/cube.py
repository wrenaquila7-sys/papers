"""Outward-rounded certificate for the ten-facet theorem. Python 3.9+.
The interval class is adapted from W. Aquila, Isoperimetry for four-polytopes and the volume of the 600-cell.
"""

import sys
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
S = 10**70


class I:
    """Closed interval [l/S,h/S] with outward rounding."""

    __slots__ = "h", "l"

    def __init__(self, l, h):
        assert type(l) is type(h) is int and l <= h
        self.l, self.h = l, h

    def __neg__(x):
        return I(-x.h, -x.l)

    def __add__(x, y):
        if type(y) is int:
            return I(x.l + y * S, x.h + y * S)
        return I(x.l + y.l, x.h + y.h)

    __radd__ = __add__

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return (-x) + y

    def __mul__(x, y):
        if type(y) is int:
            return I(x.l * y, x.h * y) if y >= 0 else I(x.h * y, x.l * y)
        if x.l >= 0 and y.l >= 0:
            return I(x.l * y.l // S, -((-x.h * y.h) // S))
        p = (x.l * y.l, x.l * y.h, x.h * y.l, x.h * y.h)
        return I(min(p) // S, -((-max(p)) // S))

    __rmul__ = __mul__

    def inv(x):
        assert x.l * x.h > 0
        return I(S * S // x.h, -((-S * S) // x.l))

    def __truediv__(x, y):
        if type(y) is int and y > 0:
            return I(x.l // y, -((-x.h) // y))
        return x * iv(y).inv()

    def __rtruediv__(x, y):
        return x.inv() * y

    def sqrt(x):
        assert x.l >= 0
        return I(isqrt(x.l * S), 1 + isqrt(x.h * S))

    def __pow__(x, n):
        assert type(n) is int and n >= 0
        if not n:
            return iv(1)
        z = x ** (n // 2)
        return z * z * x if n % 2 else z * z

    def __repr__(x):
        base = 10**18

        def show(z):
            units, decimals = divmod(abs(z), base)
            return ("-" if z < 0 else "") + f"{units}.{decimals:018d}"

        return "[" + show(x.l * base // S) + "," + show(-((-x.h * base) // S)) + "]"


def iv(x):
    if type(x) is I:
        return x
    assert type(x) is int
    return I(S * x, S * x)


def rat(n, d):
    return iv(n) / d


def positive(*args):
    for x in args:
        assert x.l > 0, x


def atan_inv(n):
    terms = [rat((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(60)]
    return sum(terms) + I(0, rat(1, 121 * n**121).h)


pi = 16 * atan_inv(5) - 4 * atan_inv(239)
positive(pi - 3, 4 - pi, pi - rat(314159, 100000), rat(314160, 100000) - pi)
# Equal-area cap comparison. A strict upper enclosure for the cap
# threshold suffices, as the bound decreases in that threshold.
for count, numerator in [
    (6, 4818),
    (7, 5243),
    (12, 6451),
    (13, 6599),
    (14, 6731),
    (15, 6849),
]:
    t = rat(numerator, 10000)
    positive(t, 1 - t, 4 - count * (2 - 3 * t + t**3))
    bound = count * pi**2 * (1 / t**2 - 1) ** 2 / 10
    positive(bound - 32 - 4 * (pi - 2) * (10 - count))
positive(8 * pi**2 / 15 - 32 + 24 * (pi - 2))
assert 5**5 * 32 == 100000

lower, b = rat(2, 5), rat(8, 5)
z = 25 * (pi - 2) / 4
c = -12 * (5 + z) / pi**2
F = 160 * (pi - 2) / pi**2
beta = pi**2 / 8
# Allows a negative control to remove the quadratic correction.
K = iv(0 if "--affine" in sys.argv else 1)


def zero(x):
    assert x.l <= 0 <= x.h and x.h - x.l < S // 10**8, x


J = pi**2 / 12
zero(5 + J * c + beta * F * 5 / 16)
zero(-50 - J * c * 20 / pi - beta * F * 5 / 16 * 12 / pi)
zero(beta * F / 5 - 4 * (pi - 2))
zero(5 * 32 + 32 * J * c + 10 * beta * F)


def a(i):
    return rat(2 * i, i + 1)


def h(i):
    return rat(2, 4 - i)


def shift(i):
    return rat(i + 1, i * (i - 1))


def q(y):
    return (1 - y / 2).sqrt()


# Analyticity and the Cauchy bounds on the disks used in the proof.
R = rat(4, 5)
M = 10**12
m = 5**5 + (16 * (-c) * (rat(2, 3) + 1 + rat(1, 3)) + F) * 100 * 5
positive(F, -c, 10**6 - m, lower, 1 - b / 2)
m, w = iv(10**6), iv(0)
for i in (1, 2, 3):
    m, w = 5 * m, 5 * (w + a(i) * 50 * m)
    positive(M - m, M - w)
positive(rat(9, 10) - rat(3, 50) - R)
positive(1 - (1 + rat(9, 10)) / 2, 1 - rat(9, 10))
positive(5**2 * (1 - (1 + rat(9, 10)) / 2) - 1)
for i in (1, 2, 3):
    positive(R - (a(i) - 1))
zero(1 - lower - rat(3, 5))
zero(b - 1 - rat(3, 5))
zero(1 - b / 2 - rat(1, 5))

# In this estimate the first input is already Phi (no extra 1/q).
N = 200


def symmetric(t):
    return I(-t.h, t.h)


next_coef = symmetric(M / R ** (N + 1))


def tail(k):
    assert 0 <= k <= 2
    # Ratio at most 4/5 after the first omitted term.
    first = N + 1
    positive(rat(4, 5) - rat(3, 4) * rat(first + 1, first + 1 - k))
    v = 5 * M * rat(3, 4) ** first * first**k / rat(3, 5) ** k
    positive(rat(1, 1000) - v)
    return symmetric(v)


tails = [tail(k) for k in range(3)]


def evalp(f, x, k=0):
    assert abs(x.l) * 5 <= 3 * S and abs(x.h) * 5 <= 3 * S
    r = iv(0)
    for j in range(N, k - 1, -1):
        r = r * x + f[j] * (1 if not k else j if k == 1 else j * (j - 1))
    return r + tails[k]


def prod(f, g):
    return [sum(f[j] * g[n - j] for j in range(n + 1)) for n in range(N + 1)]


def power(r):
    # q^(-r)=(sqrt(2))^r (1-x)^(-r/2)
    f = [iv(2).sqrt() ** r]
    for n in range(1, N + 1):
        f.append(f[-1] * (r + 2 * n - 2) / (2 * n))
    return f


Q = power(1)


def init():
    # Phi = q^-5 + y^-2 ((F+32c/3)/q - 16c + 16c q^2/3)
    g = [(F + 32 * c / 3) * w for w in Q]
    g[0] = g[0] - 16 * c + 8 * c / 3
    g[1] = g[1] - 8 * c / 3
    v = prod([iv((-1) ** j * (j + 1)) for j in range(N + 1)], g)
    return [u + w for u, w in zip(power(5), v)]


def solve(i, f):
    r = [None] * (N + 1) + [next_coef]
    for j in range(N, -1, -1):
        r[j] = (f[j] + h(i) * (a(i) - 1) * (j + 1) * r[j + 1]) / (1 + j * h(i))
    return r


def coeffs():
    p = [init()]
    w = [[iv(0)] * (N + 1)]
    for i in (1, 2, 3):
        U, H = (p[0], w[0]) if i == 1 else (prod(p[-1], Q), prod(w[-1], Q))
        A = solve(i, U)
        B = solve(i, [H[j] + h(i) * a(i) * (j + 1) * A[j + 1] for j in range(N + 1)])
        p.append(A[:-1])
        w.append(B[:-1])
    return p, w


P, W = coeffs()


def AB(y):
    return ([evalp(f, y - 1) for f in P], [evalp(f, y - 1) for f in W])


def bernstein(L, M, R):
    return L.l > 0 and R.l > 0 and (M.l > 0 or (L * R - M**2).l > 0)


def prove_mid(y):
    A, B = AB(y)
    D = [iv(0)] + [evalp(f, y - 1, 1) for f in W[1:]]
    if min((h(1) * D[1] - K).l, D[2].l, D[3].l, (-B[3]).l, evalp(P[3], y - 1, 2).l) <= 0:
        return False
    E = lambda i: (A[i - 1] - (1 + shift(i) * y) * B[i - 1]) / q(y) - A[i] + B[i]
    if E(3).l <= 0:
        return False
    w = y / a(2)
    T = a(2) * D[2] * (w - 1) ** 2
    L = E(2) + K * (1 + 3 * y) / q(y)
    H = (E(2) + T) / 2 + K * ((1 - w) + y / 2 * (3 - 5 * w / a(2))) / q(y)
    U = T + K * (w - 1) ** 2 / q(y)
    return L.l > 0 and (H.l > 0 or bernstein(L, H, U))


def partition(test, l, r, depth=0):
    if test(I(l.l, r.h)):
        return 1
    assert depth < 20, (test, l, r)
    t = (l + r) / 2
    return partition(test, l, t, depth + 1) + partition(test, t, r, depth + 1)


def prove_low():
    A, B = AB(lower)
    positive(1 + c / q(lower) + F / lower**2 - A[1] + B[1] - K)
    positive(3 - 5 * lower / a(2) ** 2)
    for i in (1, 2, 3):
        positive(A[i], -B[i], 1 - lower / a(i))
    for i in (2, 3):
        for s in (iv(0), lower / a(i)):
            positive(A[i - 1] + (s - 1) * B[i - 1] - A[i] - (s - 1) * B[i])


A, B = AB(b)
D3 = evalp(P[3], b - 1, 1)
H3 = evalp(W[3], b - 1, 1)
# Enclosures of contact (proved exactly by sector differentiation).
zero(A[3])
zero(b * D3 + B[3])
gamma = -b * H3 / B[3] - 1
positive(gamma, -B[3], D3, H3)
# Two independent affine coefficients of the continuation match.
zero(gamma + 1 + b * H3 / B[3])
for v in (0, 1):
    J3 = A[3] + (v - 1) * B[3]
    zero((-(gamma * J3 + v * B[3]) / b - D3 - (v - 1) * H3) / H3)
positive(A[0], 1 / q(b) ** 5 + c - q(b) ** 2 * A[0])


def prove_high(x):
    v = b * x
    J1 = A[1] + (v - 1) * B[1] + K * (v - 1) ** 2
    rhs = J1 - h(1) * (1 - x) * (gamma * J1 + v * (B[1] + 2 * K * (v - 1)))
    if (A[0] - rhs).l <= 0:
        return False
    v = b * x / a(2)
    J2 = A[2] + (v - 1) * B[2]
    for r in (iv(0), b * (1 - x)):
        L = (
            A[1]
            + (v - 1 - shift(2) * r) * B[1]
            + K * ((v - 1) ** 2 + r * (3 - 5 * v / a(2)))
        ) / q(b)
        for y in (b, iv(2)):
            w = 1 - y / 2
            R = (
                w * J2 - ((b * (1 - x) - r) / b) * ((w * gamma + y / 4) * J2 + w * v * B[2])
            ) / (1 - b / 2)
            if (L - R).l <= 0:
                return False
    return True


if __name__ == "__main__":
    print("c, F, gamma", c, F, gamma)
    bad = (A[1] - (1 + shift(2) * b) * B[1]) / q(b) - A[2] + B[2]
    positive(-3841 - 1000 * bad, 1000 * bad + 3842)
    print("uncorrected triangle corner", bad)
    prove_low()
    mid = partition(prove_mid, lower, b)
    upper = partition(prove_high, iv(0), iv(1))
    assert (mid, upper) == (13, 24)
    print("PASS cube", mid, "middle and", upper, "upper intervals")
