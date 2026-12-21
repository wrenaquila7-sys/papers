"""Unit gaps in dimension 24. Run python3 -I -B anc/replay.py.
All bounds are rational. Only the printed approximations use floating point.
"""

import re
from fractions import Fraction as F
from itertools import zip_longest
from math import factorial, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required")
D = 1 << 42
N = 512
Q = 2 * N * D
J = 80
eps = F(1, 320)
slack = F(37, 10000)


def atan_bounds(n):
    # Alternating series through index 31 (lower), then 32 (upper).
    a = sum(F((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(32))
    return a, a + F(1, 65 * n**65)


a, b = atan_bounds(5)
c, d = atan_bounds(239)
p = F("3.141592653589793238462643383279502884197")
P = p + F(1, 10**39)
assert p < 16 * a - 4 * d < 16 * b - 4 * c < P


def alpha(k, pi):
    # alpha_1=2, alpha_k alpha_{k-1}=2*pi*(k-1).
    x = F(2)
    for j in range(2, k + 1):
        x = 2 * pi * (j - 1) / x
    return x


al = [0] + [alpha(k, p) for k in range(1, 25)]
ah = [0] + [alpha(k, P) for k in range(1, 25)]
assert al[23] > F("11.8") and al[24] > 12 and min(al[1:24]) >= 2 and max(ah[1:24]) < 12
assert 11 - 7 * P / 2 - 22 * eps**2 - slack > F(22, 8 * J**2)
assert F(23, 2) - 11 * P / 3 - F(575, 24) * eps**2 - F(23, 8 * J**2) > -F(".02")
assert al[22] / 12 - ah[22] * P * eps**2 / 6 > F(".75")
S = 1 << 128


def ceildiv(a, b):
    return -((-a) // b)


def ceilroot(x):
    k = isqrt(x.numerator // x.denominator)
    return k + 1


def lambdas(s):
    z = 1 / (1 + s * s)
    if s < F(1, 2):
        # Twice-integrated expansion of H'' at 0. For k<=23 and j>=71
        # successive absolute terms decrease since s^2 < 1/4.
        out = [0]
        for k in range(1, 24):
            term = k * s * s / 2
            w = term
            for j in range(1, 72):
                term *= -s * s * (k + 2 * j) * (2 * j - 1) / ((2 * j + 1) * (2 * j + 2))
                w += term
            out.append(1 - ah[k] * s / 2 + w)
        return out
    # lambda_k = z^(k/2) - k*s*z^((k+1)/2) sum_{j>=0} c_j z^j/(k+1+2j)
    # c_j=binom(2j,j)/4^j. Majorize each summand and the geometric tail.
    assert z <= F(4, 5)
    den, num = z.denominator, z.numerator
    series = [0] * 24
    power = S
    for j in range(356):
        for k in range(1, 24):
            series[k] += ceildiv(power, k + 1 + 2 * j)
        power = ceildiv(power * num * (2 * j + 1), den * (2 * j + 2))
    root = ceilroot(z * S * S)
    assert (root - 1) ** 2 <= z * S * S < root**2
    low = [F(1), F(root - 1, S)]
    high = [F(1), F(root, S)]
    for k in range(2, 25):
        low.append(low[-2] * z)
        high.append(high[-2] * z)
    return [0] + [
        low[k] - k * s * high[k + 1] * F(series[k] + 5 * power, S) for k in range(1, 24)
    ]


def initial(k):
    a = (Q * (-ah[k] * eps / 2 + p * (k - 1) * eps**2 / 6)) // 1
    b = (-Q * P * (k - 1) * eps**2 / 3) // 1
    c = (Q * al[k] * p * max(k - 2, 0) * eps**3 / 12) // 1
    coeff = [None] * (2 * N + 1)
    for i in range(N + 1):
        u = F(i, N)
        w = u * (1 - u)
        coeff[2 * i] = (Q * u + w * (a + b * u + c * w)) // 1
        if i:
            coeff[2 * i - 1] = (coeff[2 * i] + coeff[2 * i - 2]) // 2 + (
                (-4 * eps * Q / N**2) // 1
            )
    assert coeff[0] == 0 and coeff[-1] == Q and min(coeff) >= 0 and max(coeff) <= Q
    return coeff


def geometry():
    # For N >= 4, the chain volume per ball is at least 11*pi/48.
    assert 2 * (11 * p / 48) ** 2 > 1
    # Polynomial at small slopes and the coefficients of the slab estimate.
    assert (J, N, D, Q, eps, slack) == (80, 512, 2**42, 2**52, F(1, 320), F(".0037"))
    assert 6 * eps + 7 * P * eps**2 / 2 + 5 * P * eps**3 < 1
    assert 7 * P * eps + 15 * P * eps**2 < 1
    # w in [0,1/4] gives |2-12w| <= 2 for the second derivative of w^2.
    assert abs(2 - F(12, 4)) <= 2 and F(12 * 20 * 2, 12) == 40
    assert 12 + 21 * P * eps + 40 * P * eps**2 < 16
    assert F(".02") * F(81, 80) ** 2 < F(".021")
    assert slack * al[23] / 44 > F(".0009")
    assert F(".75") * al[23] / 22 > F(".40")
    l = F(".08")
    assert al[23] - 22 * P * l > 6 and p > 3
    assert F(".18") + 2 * l == F(".34")
    assert 3 * l > F(".021") * F(".18") ** 2
    assert F(".40") * (1 - F(".34") ** 2) / 3 > F(".021") * F(".18") ** 2
    # Integrate the two affine pieces of the tilt weight.
    x, y, z = F(".18"), F(".2"), F(".4")
    M = F(".13")
    n = 22
    R = F(".2")
    assert F("2.6") * (x - M) == M and F("2.6") < 3
    assert 1 / M < 8 and z - x == F(".22")
    assert 50 * (y - x) == 1 == F("1.8") - 4 * y and F("1.8") - 4 * z > 0

    def integral(i):
        def part(a, b, m, t):
            return m * (b ** (i + 2) - a ** (i + 2)) / (i + 2) + t * (
                b ** (i + 1) - a ** (i + 1)
            ) / (i + 1)

        return (part(x, y, 50, -50 * x) + part(y, z, -4, F("1.8"))) / M

    assert integral(0) == 1 and (integral(1) - x) / (z - x) > F(1, 3)
    assert 3 / M < 24 and 3 * 50 / M < 1200
    c = F(4**11 * factorial(11) ** 2, factorial(22)) / P
    assert c > F("1.8")
    for i in range(180, 400):
        a, b = F(i, 1000), F(i + 1, 1000)
        assert F("1.8") / (1 + b * b) ** 12 >= min(1, F("1.8") - 4 * a)
    assert (12 - 23 * P * l) * M / F("1.08") > F(".6")
    assert p * M > F(".4")
    assert 1 + z * z < F("1.08") ** 2
    assert (3 * M) ** 2 * 2 < F(".6") ** 2
    assert M * M * (n * z * 24 + 1200) < 24
    # Divergence, clipping and jumps.
    assert F(4, 27) * F(n, n - 1) ** 2 < F(".17")
    r3, r6 = F("1.733"), F("2.45")
    assert r3 * r3 > 3 and r6 * r6 > 6
    cost = 3 * F(".17") * n / R**2 + 6 * r3 + M * r6 / l
    assert cost / 1000 < F(".30")
    assert F(22, 1000) * (M * (1 + z * 24) + M * M / l) < F(".036")
    wall = 2 * R * 2 * F("1.08") / 1000
    assert 2 * F("1.08") == F("2.16")
    assert wall == F(".000864")
    assert F(".30") + F(".6") * wall < F(".301")
    assert F(".036") + 24 * wall < F(".057")
    residual = (
        F(n, 1000) - F(".021"),
        F(".40") - F(".301"),
        F(".60") - F(".057"),
        F(".0009") - wall,
    )
    assert residual == (F(".001"), F(".099"), F(".543"), F(".000036"))
    print("Gap coefficients", *residual)


def multipliers():
    rows = [[j * D for j in range(2 * N + 1)]] + [initial(k) for k in range(1, 23)]
    before = eps
    mu = F(1, 2) - ah[22] * eps / 12 + al[22] * p * eps**3 / 18
    minimum = [1, 1, 1]
    surplus = Q
    count = [0, 0, 0]
    knots = {424: F(".13"), 464: F(".18"), 480: F(".20"), 800: F("3.2")}
    for col in range(1, 801):
        step = eps * 2 ** ((col - 1) // J) / J
        s = before + step
        h = eps * 2 ** (col // J) / J
        assert s == h * (J + col % J)
        if col in knots:
            assert s == knots[col]
        vals = lambdas(s)
        for k in range(1, 24):
            pen = k * h * h / (8 * (1 + before**2) ** (1 + k // 2))
            L = ((vals[k] - pen) * D) // 1 if col < 800 else 0
            if k == 22 and s <= F(".2"):
                L -= 1 + (slack * s * s * D) // 1
            assert 0 <= L <= D and F(L, D) <= vals[k] - pen - (
                slack * s * s if k == 22 and s <= F(".18") else 0
            )
            A = (D * s * al[k]) // 1
            assert 0 < A <= 40 * D and F(A, D) <= s * al[k]
            if k == 22 and s <= F(".2"):
                assert F(L, D) + slack * s * s <= vals[k] - pen
            if k == 23:
                g = rows[22]
                f = F(
                    sum(g[j] + g[j + 1] + g[j + 2] for j in range(0, 2 * N, 2)), 3 * N * Q
                )
                m = F(L, D) + F(A, D) * f - 1
                if s <= F(".13"):
                    minimum[0] = min(minimum[0], m / s**2)
                if s >= F(".13"):
                    minimum[1] = min(minimum[1], m)
                if before < F(".18"):
                    minimum[2] = min(minimum[2], (mu - f) / step)
                count[0] += s <= F(".13")
                count[1] += s >= F(".13")
                count[2] += before < F(".18")
                mu = f
                continue
            cap = rows[k]
            g = rows[k - 1]
            out = [0] * (2 * N + 1)
            for j in range(0, 2 * N, 2):
                x = g[j]
                y = min(g[j + 2], 2 * g[j + 1] - x)
                left = out[j]
                mid = min(cap[j + 1], left + L + A * x // Q)
                candidate = mid + L + A * y // Q
                right = min(cap[j + 2], candidate)
                # Elevate the derivative to degree two before comparing rows.
                assert (mid - left - L) * Q <= A * g[j]
                assert (right - left - 2 * L) * Q <= 2 * A * g[j + 1]
                assert (right - mid - L) * Q <= A * g[j + 2]
                assert 0 <= left <= mid <= right <= Q
                assert mid <= cap[j + 1] and right <= cap[j + 2]
                out[j + 1], out[j + 2] = mid, right
            assert out[-1] == Q
            surplus = min(surplus, candidate - Q)
            rows[k] = out
        before = s
    assert before == F(16, 5)
    assert count == [424, 377, 464]
    assert surplus == 5908040
    assert minimum[0] > -F(".01960") and minimum[1] > F(".0000095")
    assert minimum[2] > F(".7875")
    assert 800 * 22 * N == 9011200
    print(800 * 22, "rows and", 800 * 22 * N, "quadratics")
    print("Minimum endpoint surplus in units 1/Q", surplus)
    print("Column counts", *count)
    print("Lower bounds on M/s^2, M and -F' (approx)", *[float(x) for x in minimum])


# Each record in constants.txt is a complete formula, a heading or the
# sequence of numbers in the prose of a section. Keep all occurrences.
# Compare exact records so a longer decimal cannot match a shorter one.
FORMULA = re.compile(
    r"\$[^$]*\$|\\\[.*?\\\]|"
    r"\\begin\{(align\*?|equation\*?|gather\*?)\}.*?\\end\{\1\}",
    re.DOTALL,
)
NUMBER = re.compile(
    r"[+-]?(?:[0-9]*\.[0-9]+|[0-9]+)|"
    r"\b(?:zero|one|two|three|four|five|six|seven|eight|nine|ten|"
    r"half|third|quarter|twice|double|hundred|thousand|million|billion)\b",
    re.IGNORECASE,
)


def records(source):
    """Extract the ordered numerical statements in this manuscript's TeX."""
    body = source.split(r"\begin{abstract}", 1)[1].split(r"\begin{thebibliography}", 1)[0]
    parts = re.split(r"\\(?:sub)?section\{([^{}]+)\}", body)
    for heading, section in zip(["Abstract"] + parts[1::2], parts[::2]):
        yield "[" + heading + "]"
        prose = FORMULA.sub(" ", section)
        assert "$" not in prose and r"\[" not in prose
        numbers = NUMBER.findall(prose)
        if numbers:
            yield "Prose  " + " ".join(numbers)
        for match in FORMULA.finditer(section):
            item = match.group()
            if NUMBER.search(item) or r"\pi" in item or r"\infty" in item:
                yield " ".join(item.split())


def printed_constants():
    """Compare the printed data before the independent rational calculations."""
    anc = Path(__file__).resolve().parent
    source = (anc.parent / "main.tex").read_text(encoding="ascii")
    data = (anc / "constants.txt").read_text(encoding="ascii").splitlines()
    for i, (expected, found) in enumerate(zip_longest(data, records(source)), 1):
        if expected != found:
            raise ValueError(
                f"Numerical record {i} differs\nExpected {expected!r}\nFound {found!r}"
            )


if __name__ == "__main__":
    printed_constants()
    geometry()
    multipliers()
