"""Rational bounds for Lattice points, diameter and the two radius conjectures of Wills.
Run python3 -I -B anc/replay.py with Python 3.9 or later.
Only the printed approximations use floating point.
"""

import re
from fractions import Fraction as Q
from itertools import zip_longest
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def atan(x):
    s = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(35))
    return (s - x**71 / 71, s)


A, B = atan(Q(1, 5)), atan(Q(1, 239))
p0 = Q("3.141592653589793238462643383279502884197")
p1 = p0 + Q(1, 10**39)
assert p0 < 16 * A[0] - 4 * B[1] < 16 * A[1] - 4 * B[0] < p1 < Q(22, 7)


def taylor(x, integrate=False):
    # At x in [0,30], the tail terms past 160 decrease in magnitude.
    # Return conservative rational brackets. Optional integral over [0,1]
    # of exp(-x*u**2), with its termwise series.
    assert 0 <= x <= 30
    term = Q(1)
    val = Q(1)
    for j in range(1, 162):
        term *= -x / j
        add = term / (2 * j + 1) if integrate else term
        val += add
    return val, val - add


def negexp(lo, hi=None, integrate=False):
    if hi is None:
        hi = lo
    assert 0 <= lo <= hi
    return taylor(hi, integrate)[0], taylor(lo, integrate)[1]


e0 = Q("2.718281828459045235360287471352662497757")
e1 = e0 + Q(1, 10**39)
u, v = negexp(Q(1))
assert e0 < 1 / v <= 1 / u < e1


def elementary():
    pi = Q(22, 7)
    # The two chords at k=2 use c=5/4, with c^(-1)=4/5.
    assert Q("1.25") == Q(5, 4) and Q("1.25") * Q(".8") == 1
    assert Q("1.25") - 1 == Q(1, 4)
    assert Q(".00007") * 101 < Q(1, 4) and 23 < Q(100, 4)
    assert 4**2 * 24 < 2 * p0 * (24 * 23) ** 2
    # The range deduced from the inradius comparison.
    assert 2 * 8**2 == 128
    assert negexp(Q(".7"))[1] < Q(1, 2)
    assert 2 * pi * e1 < Q("4.14") ** 2
    assert Q(".7") + 2 <= 12 * Q(".225")
    assert Q(".7") / 12 + Q(128, 800) < Q(".225") < 1 / (Q("4.14") + Q(1, 800))
    # Sparse binary hull. The Gaussian tail at 10 has exponent -50.
    assert 10**2 == 2 * 50 and 2 < p0 * (11 - 10)**2
    assert 50 - 46 == 4
    assert 11**2 * 2 * pi * e1 < 46**2
    assert negexp(Q("1.8"))[1] < Q(1, 6)
    assert (Q("1.8") + Q(18, 35)) / 3 < Q(5, 6)
    assert pi / 3 < Q("1.024") ** 2

    def gamma_squared(j):
        return prod(Q(i, 2) ** 2 for i in range(j, 0, -2)) * pi ** (j % 2)

    table = [908, 867, 848, 840, 839, 842, 849, 858]
    for d, n in enumerate(table, 2):
        # Formula at pi=22/7 bounds b_{d-1}^{2d} from above.
        power = (
            gamma_squared(d - 1) ** d
            * (pi / 3) ** (d * (d - 1))
            / gamma_squared(d) ** (d - 1)
        )
        assert power < Q(n, 1000) ** (2 * d) < Q(".91") ** (2 * d)
    assert (1 - Q(".91")) / 3 == Q(".03")
    assert (Q("1.024") ** 9 - 1) / 9 < Q(".03")
    assert 36 * pi / 10 < (Q(32, 25)) ** 10
    assert negexp(Q(1, 10))[0] > Q(25, 32)
    assert (1 + 3 * Q("1.024") * Q(".8")) / 4 <= Q(".865")
    assert (Q(".8") + 3 * Q("1.024")) / 4 <= Q(".968")
    assert Q(".865") ** 10 + Q(".968") ** 10 < 1
    print("Diameter table in thousandths", table)


def compute(a, s):
    y0, y1 = negexp(2 * p0 * a * s, 2 * p1 * a * s)
    U0, U1 = (1 + y0) / (1 - y0), (1 + y1) / (1 - y1)
    u0, u1 = negexp(p0 * s * s, p1 * s * s, True)
    t0, t1 = negexp(p0 * s * s, p1 * s * s)
    T0, T1 = 2 * s * u0 + t0 / (p1 * s), 2 * s * u1 + t1 / (p0 * s)
    assert T1 >= T0 > 1
    assert s < 2 * a
    z0, z1 = negexp(p0 * s * (2 * a - s), p1 * s * (2 * a - s))
    q0 = 4 * a * p0**2 * s * s * z0 / (1 - y0) ** 2
    q1 = 4 * a * p1**2 * s * s * z1 / (1 - y1) ** 2
    return U0, U1, T0, T1, U0 - q1 * T1, U1 - q0 * T0


def factor(a):
    lo, hi = negexp(a * a / (2 * e1), a * a / (2 * e0))
    return a * lo, a * hi


def base():
    # For a in [sqrt(3/pi),1], bound a exp(-a^2/(2e)) gamma(a)
    # by the factor at one times sqrt(pi/3).
    assert factor(Q(1))[1] * Q("1.024") < 1
    rows = [
        ("1", "0.450421791", "1.4"),
        ("1.4", "1.917945200", "1.648"),
        ("1.648", "2.538899176", "1.6487"),
        ("1.6487", "2.540581278", "1.648721"),
        ("1.648721", "2.540631737", None),
    ]
    assert rows[0][0] == "1" and rows[-1][2] is None
    assert all(rows[i - 1][2] == rows[i][0] for i in range(1, len(rows)))
    for left, knot, right in rows:
        a, s = Q(left), Q(knot)
        x = compute(a, s)
        y = compute(a, s + Q(1, 10**9))
        assert x[4] > 0 > y[5]
        gamma = x[1] / y[2]
        if right is None:
            h = Q(1)
        else:
            assert Q(right) ** 2 < e0
            h = factor(Q(right))[1]
        assert (h * gamma - 1) * 10**12 < Q("2.9264")
        print(
            "a >=",
            left,
            "upper excess x 1e12 on interval (approx)",
            float((h * gamma - 1) * 10**12),
        )
    a, s = Q("1.6487212707"), Q("2.540632387")
    val = compute(a, s)
    low = factor(a)[0] * val[0] / val[3]
    assert (low - 1) * 10**12 > Q("2.9263")
    print("Lower witness excess x 1e12 (approx)", float((low - 1) * 10**12))
    print("Certified 2.9263 < 10^12 (L-1) < 2.9264")


def ranges():
    # Bracket the optimizers and derive the rounded upper bounds for gamma.
    knots = [
        ("1.15", "1.182694200", "0.0001"),
        ("1.30", "1.645520650", "0.000001"),
        ("1.623", "2.478621826", "0.0000000000083"),
    ]
    errors = {}
    for a0, knot, error in knots:
        errors[Q(a0)] = Q(error)
        a, s = Q(a0), Q(knot)
        x, y = compute(a, s), compute(a, s + Q(1, 10**9))
        assert x[4] > 0 > y[5] and x[1] / y[2] < 1 + Q(error)
        print("Gamma upper bound at", a0)

    def sq(n, pi):
        return prod(Q(j, 2) ** 2 for j in range(n, 0, -2)) * pi ** (n % 2)

    scale = 10**8
    from math import comb

    small = []
    for d in range(3, 24):
        lo = []
        for j in range(d + 1):
            # positive lower bound for c_j to eight places.
            x = sq(d, p0) ** (d - j) / sq(d - j, p1) ** d
            l, r = 0, scale
            while Q(r, scale) ** (2 * d) <= x:
                r *= 2
            while l + 1 < r:
                m = (l + r) // 2
                if Q(m, scale) ** (2 * d) <= x:
                    l = m
                else:
                    r = m
            lo.append(Q(l, scale))
            assert 0 < lo[-1] and lo[-1] ** (2 * d) <= x
        for pt in [Q(1, 2 * d), Q(1, 4)]:
            y = Q("1.0001") ** d * sum(
                comb(d, j) * (Q("1.15") * pt) ** j * (1 - pt) ** (d - j) / lo[j]
                for j in range(d + 1)
            )
            small.append(y)
    assert len(small) == 42 and max(small) < Q(".998")
    print("Small dimensions, maximum of 42 upper bounds (approx)", float(max(small)))
    # Stirling bounds for c_{d/k}. log(2)>.693, log(pi*d0)<h.
    assert Q(3, 5) / 25000 <= Q(".0002")
    assert 2 * negexp(Q(".693"))[0] > 1
    assert Q(1, 1000) + Q(1, 2 * 1000**2) == Q(".0010005")
    chords = {Q("1.25"): (24, Q(".8"))}
    for d, k, t, h, c, v in [
        (100, 2, Q(".693"), 6, Q("1.37"), Q(".73")),
        (25000, 1000, Q(".0010005"), 12, Q("1.647"), Q(".99951")),
    ]:
        assert negexp(Q(h))[1] * p1 * d < 1
        chords[c] = (d, v)
        g = Q(k - 1, 2) * t - Q(h, 2 * d) - Q(k * k, 6 * (k - 1) * d * d)
        assert negexp(g)[1] * c < 1 and v ** (k - 1) * c >= 1
    # For each range use exp(-margin)+tail^n < 1.
    # The tail is at most exp(-n*(1-tail)), bounded by a reciprocal polynomial.
    from math import factorial

    data = [
        (24, 100, "1.15", "0.0001", "1.25", ".8", ".5", None, ".15"),
        (100, 25000, "1.30", ".000001", "1.37", ".73", ".5", None, ".25"),
        (25000, 10**9, "1.623", ".0000000000083", "1.647", ".99951", ".6", None, ".0002"),
        (100, None, "1.30", ".000001", "1.37", ".73", None, ".0002", ".25"),
    ]
    assert [r[:2] for r in data] == [(24, 100), (100, 25000), (25000, 10**9), (100, None)]
    assert [r[-3:] for r in data] == [
        (".5", None, ".15"),
        (".5", None, ".25"),
        (".6", None, ".0002"),
        (None, ".0002", ".25"),
    ]
    for n, m, A, E, C, V, mu, x, y in data:
        a, e, c, v, b = map(Q, [A, E, C, V, y])
        assert a < c and a > v and errors[a] == e and chords[c] == (n, v)
        if m == 10**9:
            assert c / (1 + c) >= Q(mu)
        if x is None:
            margin = Q(mu) * (1 - a / c) - m * e
        else:
            margin = n * (Q(x) * (1 - a / c) - e)
        tail = (1 + e) * (v + (a - v) * b)
        assert 0 < tail < 1 and margin > 0
        z = n * (1 - tail)
        val = negexp(margin)[1] + 1 / sum(z**j / factorial(j) for j in range(24))
        assert val < (Q(".9997") if m == 10**9 else 1)
        print("Sum upper bound (approx)", float(val))
    # a=1.15 at larger p and 24<=d<=100, two terms separately.
    assert (Q("1.0001") * (1 - Q(".15") * (1 - Q("1.15") / Q("1.25")))) ** 24 + (
        Q("1.0001") * (Q(".8") + Q(".35") / 4)
    ) ** 24 < 1
    print("Parallel volume bound through dimension 10^9")


def witnesses():
    d = 4 * 10**14
    assert d == 400000000000000
    # Bracket log(2d) at the initial dimension, halving the arguments.
    t0, t1 = Q("34.31"), Q("34.32")
    assert 2 * d * negexp(t0 / 2)[0] ** 2 > 1 > 2 * d * negexp(t1 / 2)[1] ** 2
    A = Q("34.16")
    z = Q("8.28")
    b = Q("4.14")
    gap = Q(".075")
    r = Q(1, 10**6)
    delta = Q(".006")
    assert 4 * p1 * e1 * d / (d - 1) < A < 2 * b * b
    assert (t0 - A) / 2 >= gap and z * z < 2 * t0
    assert 2 * t1 / (d - 1) < r * r
    assert 2 * p0 > Q("2.5") ** 2
    assert r + 1 / (Q("2.5") * z * z) < delta
    assert 4 * p1 * e1 * (1 + Q(1, d)) < A
    assert 1 / (1 - Q(1, 20)) == Q(20, 19)
    assert b * delta < gap and Q(1, 19) < gap
    assert (d + 1) / (2 * p0 * (d - 1) * z * z) < Q(1, 20) ** 2
    print("Single body for the three failures from dimension", d)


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
    elementary()
    base()
    ranges()
    witnesses()
