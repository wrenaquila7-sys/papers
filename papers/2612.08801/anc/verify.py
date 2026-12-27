"""Rational enclosures for the paper on unit ball coverings of three-space.

Run with python3 -I -B anc/verify.py from the source directory.
No input files are needed. Standard output is a CSV table rounded outwards.
"""
import sys
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

if not __debug__:
    raise SystemExit("Run without -O or -OO. All assertions must be active.")


class Interval:
    """Closed rational interval. Division requires a positive denominator."""

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert type(lo) in (int, F, str) and type(hi) in (int, F, str)
        self.lo, self.hi = F(lo), F(hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        other = interval(other)
        values = [x * y for x in (self.lo, self.hi)
                  for y in (other.lo, other.hi)]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lo > 0
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return interval(other) / self

    def __pow__(self, n):
        assert type(n) is int and n >= 0 and self.lo >= 0
        return Interval(self.lo ** n, self.hi ** n)

    def root(self, n=2):
        assert type(n) is int and n >= 2 and self.lo >= 0

        def bracket(x):
            a, b = F(0), max(F(1), x)
            for _ in range(128):
                mid = (a + b) / 2
                if mid ** n <= x:
                    a = mid
                else:
                    b = mid
            assert a ** n <= x <= b ** n
            return a, b

        return Interval(bracket(self.lo)[0], bracket(self.hi)[1])


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def atan(x):
    # Monotonicity, then alternating lower and upper sums at the endpoints.
    assert 0 <= x.lo <= x.hi < 1

    def series(t, n):
        return sum((-1) ** j * t ** (2*j + 1) / (2*j + 1)
                   for j in range(n))

    return Interval(series(x.lo, 32), series(x.hi, 33))


def printed_floor(x, digits):
    # Prove that rounding down to this many places gives the printed value.
    unit = F(1, 10 ** len(digits.split(".")[1]))
    assert F(digits) <= x.lo <= x.hi < F(digits) + unit


def report(name, x):
    scale = 10 ** 15

    def decimal(k):
        units, digits = divmod(abs(k), scale)
        return ("-" if k < 0 else "") + f"{units}.{digits:015d}"

    x = interval(x)
    lo = (x.lo * scale) // 1
    hi = -((-x.hi * scale) // 1)
    assert F(lo, scale) <= x.lo <= x.hi <= F(hi, scale)
    print(name, decimal(lo), decimal(hi), sep=",")


def moment(*powers):
    # Uniform mean of the product of the three (1-lambda_j)^powers[j].
    value = F(0)
    for ks in product(*(range(n + 1) for n in powers)):
        numerator = 2 * (-1) ** sum(ks)
        for n, k in zip(powers, ks):
            numerator *= comb(n, k) * factorial(k)
        value += F(numerator, factorial(2 + sum(ks)))
    return value


def local_bounds(w, q, r, C, gamma):
    K, J = F(9, 200), F(21, 25)
    P = moment(4, 0, 0) - moment(2, 2, 0)
    PU = moment(6, 0, 0) - moment(2, 2, 2)
    assert P == F(11, 90) and PU == F(97, 504)
    ratio = Interval(PU / P)
    spread = P / (w * (ratio ** 3) * ratio.root())
    assert spread.lo > F("0.04524") > K
    report("spread_lower_estimate", spread)

    # Bound the Taylor quotient on closed intervals covering [q,r].
    grid = range(976, 1006)
    scale = 1000
    assert grid.step == 1
    assert F(grid.start, scale) <= q.lo and r.hi <= F(grid.stop, scale), (
        "J grid does not cover [q, r]"
    )
    assert q.hi < 1 < r.lo
    sqrt2 = Interval(2).root()
    bounds = []
    for j in grid:
        t = Interval(F(j, scale), F(j + 1, scale))
        value = (3 + (t ** 2) * t.root() / (2 * sqrt2) - 5*t/2) / (2 - t) ** 2
        assert value.lo > J
        bounds.append(value.lo)
    assert min(bounds) > F("0.8489")
    report("least_lower_endpoint_for_J", min(bounds))

    # The basic inequality and the case away from the regular tetrahedron.
    eta, threshold = F(1, 5000), F(1, 16)
    diag = J*K - 8*C/9
    centre = F(3, 2) - 20*C
    assert diag > 0 and centre > 0
    extra = gamma * max((1 - q.lo) ** 2, (r.hi - 1) ** 2)
    assert extra < F("0.000137") < F("0.00014") <= min(diag * threshold, centre * eta)
    report("upper_bound_for_correction", extra)
    report("available_away_from_regular", min(diag * threshold, centre * eta))

    # The case close to the regular tetrahedron.
    ell, h = F("0.74"), F("1.26")
    norm = eta + Interval(threshold + 18 * eta).root()
    assert norm.hi < min(1 - ell, h - 1)
    gap = F(15, 8) * (q / h).root() / h
    assert gap.lo > F(5, 4) >= 5 * gamma
    assert J > gamma
    variance = gamma * F(5, 4) * (r / ell) ** 2 * F(4, 9) * (3*h)
    mean = 2 * gamma * (1 - q)
    rounding = C * (4 + F(16, 9) * (3*h))
    cost = variance + mean + rounding
    assert cost.hi < F("1.411") < F(3, 2)
    report("norm_upper_estimate", norm)
    report("jensen_coefficient", gap)
    report("coefficient_of_1_minus_s", cost)


def secant(label, gamma, C, a, b, q, r, dstar, claim, row):
    def slope(t):
        return 5*(t - 1)/2 + gamma*(t - 1)*(t - 1)

    def line(t, z):
        return 1 - (t ** 2)*t.root() + slope(t)*z

    left, right = line(q, a), line(r, b)
    alpha = (right - left) / (b - a)
    beta = left + alpha*(1 - a)
    gap_q = alpha - slope(q)
    gap_r = slope(r) - alpha
    for gap in (gap_q, gap_r):
        assert 0 < gap.lo <= gap.hi < C
    assert 0 < beta.lo <= beta.hi < 1 + alpha.lo
    deficit = beta / (1 + alpha)
    bound = dstar / (1 - deficit)
    assert bound.lo > F(claim)
    assert len(row) == 5
    for x, digits in zip((alpha, beta, gap_q, gap_r, bound), row):
        printed_floor(x, digits)
    report(label + "_gap_q", gap_q)
    report(label + "_gap_r", gap_r)
    report(label + "_alpha", alpha)
    report(label + "_beta", beta)
    report(label + "_deficit", deficit)
    report(label + "_bound", bound)
    return bound


def limitation(pi, w, L, dstar):
    # The apex is at the north pole. The base lies on the circle z = -u.
    # phi and psi are interior dihedral angles at a lateral and a base edge.
    u = Interval("0.3147")
    v = F(27, 32) * (1 - u) * (1 + u) ** 2
    phi = pi/2 - atan((1 + 3*u) / (24*(1 + u)).root())
    psi = pi/2 - atan(((1 - u) / (4*(1 + u))).root())
    apex = (3*phi - pi) / w
    base = (phi + 2*psi - pi) / w
    m = (apex - 1) / (L/22 - 1) - 1
    n = 3 * ((1 - base) / (1 - L/23) - 1)
    assert F("0.999") < v.lo <= v.hi < 1
    assert m.lo > 0 and n.lo > 0
    ceiling = dstar * (apex + 3*base + m + n) / (4*v + m + n)
    printed_floor(ceiling, "1.4330916282")
    assert ceiling.hi < F("1.4331")
    report("example_volume_ratio", v)
    report("example_apex", apex)
    report("example_base", base)
    report("example_m", m)
    report("example_n", n)
    report("method_upper_bound", ceiling)


def main():
    print("quantity,lower,upper")
    pi = 16*atan(Interval(1)/5) - 4*atan(Interval(1)/239)
    w = 2*atan(Interval(2).root()/5)
    L = 4*pi/w
    assert 22 < L.lo <= L.hi < 23
    dstar = 3*Interval(3).root()*w/2
    bcc = 5*Interval(5).root()*pi/24
    a, b = 22/L, 23/L
    q, r = (a ** 2).root(3), (b ** 2).root(3)
    printed_floor(L, "22.794665")
    printed_floor(dstar, "1.432281998949")
    assert F("1.4635025") < bcc.lo <= bcc.hi < F("1.4635035")
    assert F("0.976621") < q.lo <= q.hi < F("0.976622")
    assert F("1.005996") < r.lo <= r.hi < F("1.005997")
    report("pi", pi)
    report("w", w)
    report("L", L)
    report("simplex_bound", dstar)
    report("bcc_density", bcc)
    report("a", a)
    report("b", b)
    report("q", q)
    report("r", r)

    C, gamma = F(1, 25), F(1, 4)
    local_bounds(w, q, r, C, gamma)
    secant("basic", F(0), C, a, b, q, r, dstar, "1.43266633043",
           ("-0.021637", "0.000262", "0.036809", "0.036627", "1.432666330431612"))
    bound = secant("sharpened", gamma, C, a, b, q, r, dstar, "1.43271779978",
                   ("-0.024437", "0.000296", "0.033873", "0.039436", "1.432717799787235"))
    assert F("1.432717799787235") < bound.lo <= bound.hi < F("1.432717799787236")
    fraction = (bound - dstar) / (bcc - dstar)
    assert F("0.0135") < fraction.lo <= fraction.hi < F("0.0145")
    report("fraction_of_gap_closed", fraction)
    limitation(pi, w, L, dstar)
    print("PASS   covering density > 1.43271779978", file=sys.stderr)


if __name__ == "__main__":
    main()
