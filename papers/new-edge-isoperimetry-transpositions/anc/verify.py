#!/usr/bin/env python3
"""Rational interval checks for Sections 3 and 4."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial


def box(x):
    return x if isinstance(x, Interval) else Interval(x, x)


class Interval:
    def __init__(self, lo, hi):
        self.lo, self.hi = Q(lo), Q(hi)
        assert self.lo <= self.hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, y):
        y = box(y)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-box(y))

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = box(y)
        ends = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        assert y.lo > 0
        return self * Interval(1/y.hi, 1/y.lo)

    def __rtruediv__(self, y):
        return box(y) / self

    def positive(self):
        assert self.lo > 0
        return self.lo


@lru_cache(None)
def log(y):
    y = Q(y)
    assert y > 0
    if y < 1:
        return -log(1/y)
    if y > 2:
        return log(y/2) + log(2)
    z = (y-1)/(y+1)
    s = sum(2*z**(2*j+1)/(2*j+1) for j in range(16))
    return Interval(s, s + 2*z**33/(33*(1-z*z)))


def G(y):
    """The polygon of Section 3, evaluated from the right endpoint."""
    y = Q(y)
    if y <= 1:
        return box(0)
    j = 2
    while factorial(j) < y:
        j += 1
    return j*(j-1)//2 + (j-1)*log(y/factorial(j))/log(j)


def scalar():
    # Each entry is (k, v/k!, w/k!, 1000b).
    rows = [(4, Q(1, 4), Q(1, 2), 400), (4, Q(1, 2), Q(1), 350),
            (5, Q(1, 5), Q(1, 2), 330), (5, Q(1, 2), Q(1), 300)]
    thresholds = [274, 240, 212, 190, 173, 160, 147, 135, 127, 120, 112, 105, 100, 94]
    rows.extend((j, Q(1, j), Q(1), z) for j, z in enumerate(thresholds, 6))
    assert {k for k, x, y, z in rows} == set(range(4, 20))
    for k, x, y, z in rows:
        b = Q(z, 1000)
        assert Q(1, k) < b < 1
        v, w = x*factorial(k), y*factorial(k)
        J = G(v) - b*G(v*b) - (1-b)*G(v*(1-b)) - 2*(1-b)
        assert J.lo > Q(7, 1000)
        N = k + 1
        a = (k-1)*log(k*b)/log(k)
        lower = []
        for m in (v, w):
            R = 2*G(m)
            delta = G(m) - G(m/k)
            terms = (delta-a, 2*N*(delta-a)-delta/b-R+a,
                     (N*delta-R)*(N-1/b)-a*(N*N-N-R))
            lower.extend(t.lo for t in terms)
        assert min(lower) > Q(1, 10)
        print(k, x, y, z, int(10000*J.lo), int(10000*min(lower)))

    # The base cases, the analytic range of Section 3 and the constants of Section 4.
    for m in range(3, 6):
        (G(m)-Q(2*(m*m//4), m)).positive()
    (Q(9, 10)-log(2)).positive()
    (18*log(20)-4*19*log(2)).positive()
    c = 31/(32*log(32))
    (c-Q(1, 4)).positive()
    (1-c).positive()
    (Q(15, 32)-c*3*log(3)/2).positive()
    for r in (3, 8):
        (r*(1-c*log(r))-2).positive()
    (32*c-30/log(31)).positive()
    print('All scalar inequalities passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    scalar()
