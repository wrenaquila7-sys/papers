"""Exact arithmetic for the examples and bounds in the paper, Python 3.9+."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, factorial, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def coarsenings(counts):
    """All unordered lists of block sizes from identifications of colours."""
    if not counts:
        return {()}
    x, *tail = counts
    result = set()
    for parts in coarsenings(tail):
        result.add(tuple(sorted((*parts, x), reverse=True)))
        for i, value in enumerate(parts):
            joined = parts[:i] + (value + x,) + parts[i + 1:]
            result.add(tuple(sorted(joined, reverse=True)))
    return result


def parameters(parts):
    size = factorial(sum(parts)) // prod(map(factorial, parts))
    degree = sum(a * b for a, b in combinations(parts, 2))
    return size, degree


def example(counts, winner):
    """Compare log(N)/d by raising integers to positive powers."""
    candidates = {p for p in coarsenings(counts) if len(p) > 1}
    require(winner in candidates, "Invalid colour identification")
    size, degree = parameters(winner)
    for p in candidates - {winner}:
        n, d = parameters(p)
        require(size ** d > n ** degree, f"Competing profile {p}")
    print(f"{counts} gives {winner} with log({size})/{degree}")


source = "".join((Path(__file__).resolve().parents[1] / "main.tex")
                 .read_text(encoding="ascii").split())


def printed(fragment, copies=1):
    token = "".join(fragment.split())
    require(source.count(token) == copies, f"Unexpected value in main.tex for {token}")


def colour_examples():
    example((4, 4, 1), (8, 1))
    words, degree = parameters((4, 4, 1))
    size, d = parameters((8, 1))
    require(degree % d == 0, "Nonintegral degree ratio")
    printed(r"T=\log %d/%d" % (size, d))
    printed(f"{words}<{size}^{degree // d}")

    example((6, 3, 1, 1), (9, 1, 1))
    tests = [(6, 3, 1, 1), (9, 1, 1), (10, 1)]
    for parts in tests:
        printed(r"\frac{\log %d}{%d}" % parameters(parts))
    size, degree = parameters(tests[1])
    for parts in tests[::2]:
        n, d = parameters(parts)
        printed(f"{size}^{{{d}}}>{n}^{{{degree}}}")


def finite_bounds():
    # Least integer c with c(3/2 - sqrt(2)) >= 2, by squaring.
    c = 2
    while (3 * c - 4) ** 2 < 8 * c ** 2:
        c += 1
    printed(r"2/(1-1/\sqrt2)^2\le%d" % c)
    printed(r"B(q)+%dG(\min(q,1-q))" % c)
    additive = 2 * 3
    sparse = c * (1 + 2) * 2
    printed(r"T_2(n,k)+%d/n" % additive)
    printed(r"\frac1n\min\{%d,%dG(p_*)\}" % (additive, sparse))
    printed(r"\frac{%dG(p)}n E_*" % sparse)
    print(f"Binary bounds {additive}, {c}, {sparse}")

    # Four times log L + 2 inside the parentheses, then two unit costs.
    log_coefficient = 4 * (2 * 4)
    remainder = 4 * 2 + 1 + 1
    cut = ceil(log_coefficient + remainder / Q(5, 6))
    printed(r"y+%d\log u+%d" % (log_coefficient, remainder))
    printed(r"\log n+%d\log(2+\log n)" % cut)
    printed(r"\log(n!)+%dn\log(2+\log n)" % cut, 2)
    print(f"Cut bound {cut}")


def log_bounds(x):
    """Enclose log(x) by integrating the geometric series in Section 2.3."""
    require(x >= 1, "Logarithm argument below one")
    t = (x - 1) / (x + 1)
    lower = 2 * sum(t ** k / k for k in range(1, 33, 2))
    upper = lower + 2 * t ** 33 / (33 * (1 - t * t))
    return lower, upper


def finite_thresholds():
    log2_lo, log2_hi = log_bounds(Q(2))

    def binary(z):
        a, b = log_bounds(1 / (1 - z))
        c, d = log_bounds(1 / z)
        return ((1 / (1 - z) + a / (z * d)) / log2_hi,
                (1 / (1 - z) + b / (z * c)) / log2_lo)

    printed(r"z_3:=1-1/(2\log 2)")
    printed(r"F(z):=\frac1{\log 2}\left(\frac1{1-z}"
            r"+\frac{-\log(1-z)}{z\log(1/z)}\right)")
    printed(r"F(z_2)=4")
    printed(r"\sum_{j=0}^{15}\frac{t^{2j+1}}{2j+1}")
    printed(r"\frac{2t^{33}}{33(1-t^2)}")
    for colours, digits in [(2, 359497), (3, 278652)]:
        lo, hi = Q(digits, 10**6), Q(digits + 1, 10**6)
        if colours == 2:
            require(binary(lo)[1] < 4 < binary(hi)[0], "Binary threshold")
            printed(f"F(0.{digits})<4<F(0.{digits + 1})")
        else:
            require(lo < 1 - 1 / (2 * log2_lo) < 1 - 1 / (2 * log2_hi) < hi,
                    "Ternary threshold")
        rounded = round(lo * 10000)
        require(rounded == round(hi * 10000), "Ambiguous rounding")
        printed(r"z_%d\approx0.%04d" % (colours, rounded))
        interval = f"0.{digits}<z_{colours}<0.{digits + 1}"
        printed(interval)
        print(interval)


def powers():
    delta, eta = Q(1, 64), Q(1, 8)
    printed(r"2n^{-%s}" % delta, 2)
    printed(r"\delta=n^{-%s}" % delta)
    printed(r"\eta=n^{-%s}" % eta)
    losses = [1 - 3 * delta, eta / 2 - 2 * delta,
              Q(1, 2) - 2 * eta, 1 - 2 * eta]
    terms = ["n^{-%s}" % x for x in losses]
    printed("+".join(terms) + r"\log n")
    dense = Q(1, 40)
    require(min(losses) > dense, "No room for the logarithmic factors")
    uniform = min(dense, delta / 2)
    printed(r"T_2(n,k)\big(1+O(n^{-%s})\big)" % uniform)
    printed(r"O(n^{-%s})" % dense, 4)
    printed(r"C m^{-%s}\log\binom ma" % uniform)
    printed(r"m^{-%s}" % uniform, 2)
    printed(r"m^{-%s}" % (uniform / 2))
    printed(r"C n^{-%s} L_j" % (uniform / 2))
    extremal = 2 / (1 - Q(1, 2))
    printed(r"\log(n/r_{\min})}=%s+O(n^{-%s})" % (extremal, dense))
    print(f"Relative error exponents {dense} and {uniform}, prefactor {extremal}")


if __name__ == "__main__":
    colour_examples()
    finite_bounds()
    finite_thresholds()
    powers()
