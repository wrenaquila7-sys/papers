"""Exact verification of the scalar bounds in Section 9 of fuli.tex.

Python 3.10+ with the standard library. Run with assertions enabled.
The default arguments certify the inequalities on the whole parameter range.
The coarser mesh 64 32 32 should leave several signs unresolved.
Only the printed summaries use conversion to floating point.
"""

from fractions import Fraction as R
from math import factorial, comb, isqrt, lcm
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

N, M, K = map(int, sys.argv[1:] or ("2048", "128", "256"))
for size in (N, M, K):
    assert 16 <= size <= 4096 and not size & (size - 1)
S = 1 << 128


def ceildiv(a, b):
    return -(-a // b)


def root(a, up):
    """Numerator of an outward bound on (a/S)^(1/N), denominator S."""
    for _ in range(N.bit_length() - 1):
        a = isqrt(a * S) + up
    return a


def power(x, j, up):
    """Bound x^(j/N) for rational x > 0. Use up=1 above and up=0 below."""
    a = root(x.numerator * S // x.denominator + up, up)
    b = S
    while j:
        if j & 1:
            b = (a * b) // S + up
        a = (a * a) // S + up
        j //= 2
    return R(b, S)


def constants(i):
    """Lower and upper bounds for C and lower bounds for D_0 and alpha/q."""
    if i == 0:
        return R(1), R(1), None, None
    q = R(i, N)
    p = 1 + q
    T = 256
    den = 1
    for j in range(1, T + 1):
        den *= N * j + i
    prod = R(factorial(T) * N**T, den) / p
    v = q * (1 - q) / 2
    lo = prod * power((T + 1) / p, i, 0) * (1 - v / T)
    hi = prod * power((T + 1) / p, i, 1) * (
        1 - v / (T + 2) + (v / (T + 2)) ** 2 / 2
    )
    lo = R((lo * S) // 1, S)
    hi = R((hi * S) // 1 + 1, S)
    z = p / (1 + p)
    factor = R(1, 2) - z * power(z, i, 1)
    assert 0 < lo <= hi and factor > 0 and type(factor) is R
    return lo, hi, (1 - hi) / q, lo * factor / q


def expneg(z, degree):
    """Taylor polynomial for exp(-z), lower at odd and upper at even degree."""
    assert type(z) is R and z >= 0
    return sum((-z) ** j / factorial(j) for j in range(degree + 1))


def nodes():
    """Enclose h(x) exp(-x), exp(-x) and F_{1/N}(x) at positive midpoints."""
    unit = R(1, 2 * M)
    e0 = (expneg(unit, 17) * S) // 1
    e1 = (expneg(unit, 16) * S) // 1 + 1
    z, Z = e0, e1
    for j in range(24 * M):
        # x = u/v.  z/S <= exp(-x) <= Z/S.
        u, v = 2 * j + 1, 2 * M
        assert 0 < z <= Z < S
        h = S * S // (S - z) - ceildiv(v * S, u)
        H = ceildiv(S * S, S - Z) - v * S // u
        inc = root(u * z * S // (v * (S - z)), 0)
        Inc = root(ceildiv(u * Z * S, v * (S - Z)), 1)
        assert 0 < h <= H <= S and 0 < inc <= Inc
        yield h * z // S, ceildiv(H * Z, S), z, Z, inc, Inc
        for _ in range(2):
            z, Z = z * e0 // S, ceildiv(Z * e1, S)


def moments():
    """Yield lower and upper triples (m, n, d_3) for q = i/N."""
    grid = list(nodes())
    low = [node[0] for node in grid]
    high = [node[1] for node in grid]
    err = R(26 * (M + 1), 24 * M**3)
    tail = R(1, 2**34)
    assert sum(R(1, factorial(i)) for i in range(7)) ** 24 > 2**34
    for _ in range(N + 1):
        a = b = c = A = B = C = 0
        for j, (_, _, z, Z, inc, Inc) in enumerate(grid):
            # l,u enclose S h(x) exp(-x) F(x) at the current q.
            l, u = low[j], high[j]
            a += l
            b += l * z
            c += l * z * z
            A += u
            B += u * Z
            C += u * Z * Z
            low[j] = l * inc // S
            high[j] = ceildiv(u * Inc, S)
        yield (
            [R(val, M * S**k) - err for k, val in enumerate((a, b, c), 1)],
            [R(val, M * S**k) + err + tail for k, val in enumerate((A, B, C), 1)],
        )


def finite():
    """Series bounds for the rays and the lower bound in the rank estimate."""
    for j, r in [(2, 60), (3, 45), (4, 36)]:
        z = sum(R(1, i * (i + 2) * comb(i + j + 1, i)) for i in range(1, 41))
        z -= R(1, 6 * (j + 2))
        assert z + R(1, 40 * comb(41 + j, 40)) < R(r, 1000)
    e_lower = sum(R(1, factorial(i)) for i in range(5))
    assert R(24, 1000) * R(3, 4) * (1 - 1 / e_lower) > R(11, 1000)
    val = R(0)
    for i in range(1, 33):
        t = R(i, 8)
        diff = expneg(2 * t - R(1, 4), 37) - expneg(2 * t, 36)
        negder = (1 - (2 + t) * expneg(1 + t, 36)) / (1 + t) ** 2
        assert diff > 0 and negder > 0
        val += diff * negder / 8
    assert type(val) is R and val > R(24, 1000)
    print("Finite comparisons passed. Gain integral lower bound", float(val))


def diagonal(d0, d1, d2, d3):
    """Use the appropriate endpoint for each power on every k interval."""
    coeff = (d0, d1, d2, d3)
    den = lcm(*(v.denominator for v in coeff))
    w, x, y, z = (int(v * den) for v in coeff)
    assert x < 0 and y > 0 and z < 0
    assert all(v * den == j for v, j in zip(coeff, (w, x, y, z)))
    score = min(
        w * K**3 + x * j * K**2 + y * (j - 1) ** 2 * K + z * j**3
        for j in range(1, K + 1)
    )
    return R(score, den * K**3)


def verify():
    worst = {}

    def record(label, val, idx):
        assert type(val) is R
        if label not in worst or val < worst[label][0]:
            worst[label] = val, idx

    gen = moments()
    _, ch, _, _ = constants(0)
    _, upper = next(gen)
    for i in range(1, N + 1):
        # q,Q and p,P are interval endpoints. C lies in [c,ch].
        q, Q = R(i - 1, N), R(i, N)
        p, P = 1 + q, 1 + Q
        c, next_ch, D, alpha = constants(i)
        lower, next_upper = next(gen)
        m, n, d = lower
        U, V, W = upper
        # D and alpha bound D_0 and alpha/q below.
        if Q <= R(1, 2):
            lam = 1
        elif Q <= R(5, 8):
            lam = R(1, 2)
        elif Q <= R(11, 16):
            lam = R(1, 4)
        else:
            lam = 0
        A, B = R(11, 1000) * lam, R(24, 1000) * lam
        A0 = p * D / 2 - (p + 2) / (2 * (p + 1))
        record("ray4", A0 - R(36, 1000), i)
        ray = alpha / 3 - max(R(0), R(60, 1000) - A0) / 3
        record("rays", ray - max(R(0), R(45, 1000) - A0) / 2, i)
        X = D - (P + 1) * ch / 2 - U
        X = X / (p if X < 0 else P)
        H = c / 2 - U + n
        record("corner", X + A, i)
        if lam:
            record("slope", H - B, i)
        else:
            J = q * (n - W)
            H1 = ch / 4 - m / 2 + W / 2
            record("curvature", J, i)
            record("first moment", H - H1 * (q if H1 <= 0 else Q), i)
            # The corner and curvature tests require X and J both positive.
            record("curved edge", 2 * J * X - min(R(0), H) ** 2, i)
        d0 = D - ch * (P + 2) / 2
        assert c / 2 - U < 0 and n > 0
        d1 = (P + 1) * (c / 2 - U) - P * (B - A)
        d2 = p * (p + 1) * n / 2
        d3 = -P * Q * W / 2
        record("diagonal", diagonal(d0, d1, d2, d3), i)
        ch, upper = next_ch, next_upper
    print("N,M,K", N, M, K)
    for label, (val, idx) in worst.items():
        print(label, "min lower bound", float(val), "on tile", idx,
              "PASS" if val > 0 else "FAIL")
    assert len(worst) == 8
    return all(val > 0 for val, idx in worst.values())


if __name__ == "__main__":
    finite()
    if not verify():
        sys.exit(1)
    print("PASS")
