# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""Interval arithmetic on fixed-point integers, Python standard library only.

A number is an interval [lo, hi] * 2^-P with Python ints lo <= hi.  Every operation rounds the lower end down and the
upper end up, so each result contains every exact result for points of the operands (outward rounding by construction).
Addition, subtraction and multiplication by integers are exact.  Products and quotients of intervals are floored /
ceiled after the exact integer operation.  Square roots use math.isqrt.  pi and arctan are computed from series with
explicit remainder bounds, inside this arithmetic.
"""
from fractions import Fraction
import math
P = 200
ONE = 1 << P

def _fdiv(a, b):
    return a // b

def _cdiv(a, b):
    return -(-a // b)

class I:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        if lo > hi:
            raise ValueError('empty interval')
        self.lo = lo
        self.hi = hi

    def __repr__(self):
        return '[%.17g, %.17g]' % (self.flo(), self.fhi())

    def flo(self):
        return _tofloat(self.lo)

    def fhi(self):
        return _tofloat(self.hi)

    def mid_float(self):
        return _tofloat((self.lo + self.hi) // 2)

    def rad_float(self):
        return _tofloat(self.hi - self.lo) / 2

    def __add__(self, o):
        if isinstance(o, I):
            return I(self.lo + o.lo, self.hi + o.hi)
        if not isinstance(o, (int, Fraction)):
            return NotImplemented
        o = cv(o)
        return I(self.lo + o.lo, self.hi + o.hi)
    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, I):
            return I(self.lo - o.hi, self.hi - o.lo)
        if not isinstance(o, (int, Fraction)):
            return NotImplemented
        o = cv(o)
        return I(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        if not isinstance(o, (int, Fraction)):
            return NotImplemented
        return cv(o) - self

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __mul__(self, o):
        if isinstance(o, int):
            if o >= 0:
                return I(self.lo * o, self.hi * o)
            return I(self.hi * o, self.lo * o)
        if isinstance(o, Fraction):
            return (self * o.numerator).divint(o.denominator)
        if not isinstance(o, I):
            return NotImplemented
        a, b, c, d = (self.lo, self.hi, o.lo, o.hi)
        if a >= 0:
            if c >= 0:
                lo, hi = (a * c, b * d)
            elif d <= 0:
                lo, hi = (b * c, a * d)
            else:
                lo, hi = (b * c, b * d)
        elif b <= 0:
            if c >= 0:
                lo, hi = (a * d, b * c)
            elif d <= 0:
                lo, hi = (b * d, a * c)
            else:
                lo, hi = (a * d, a * c)
        elif c >= 0:
            lo, hi = (a * d, b * d)
        elif d <= 0:
            lo, hi = (b * c, a * c)
        else:
            lo, hi = (min(a * d, b * c), max(a * c, b * d))
        return I(lo >> P, -(-hi >> P))
    __rmul__ = __mul__

    def divint(self, k):
        """division by a nonzero int"""
        if k > 0:
            return I(self.lo // k, -(-self.hi // k))
        return (-self).divint(-k)

    def __truediv__(self, o):
        if isinstance(o, int):
            return self.divint(o)
        if isinstance(o, Fraction):
            return (self * o.denominator).divint(o.numerator)
        if not isinstance(o, I):
            return NotImplemented
        c, d = (o.lo, o.hi)
        if c > 0:
            pass
        elif d < 0:
            return -self / -o
        else:
            raise ZeroDivisionError('interval division by an interval containing 0: %r' % (o,))
        a, b = (self.lo << P, self.hi << P)
        lo = a // d if a >= 0 else a // c
        hi = -(-b // c) if b >= 0 else -(-b // d)
        return I(lo, hi)

    def __rtruediv__(self, o):
        if not isinstance(o, (int, Fraction)):
            return NotImplemented
        return cv(o) / self

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        if k == 0:
            return I(ONE, ONE)
        if k % 2 == 0:
            return self.sqr() ** (k // 2)
        r = self
        for _ in range(k - 1):
            r = r * self
        return r

    def sqr(self):
        a, b = (self.lo, self.hi)
        if a >= 0:
            lo, hi = (a * a, b * b)
        elif b <= 0:
            lo, hi = (b * b, a * a)
        else:
            lo, hi = (0, max(a * a, b * b))
        return I(lo >> P, -(-hi >> P))

    def sqrt(self):
        if self.lo < 0:
            if self.lo > -16:
                lo = 0
            else:
                raise ValueError('sqrt of an interval with negative part %r' % (self,))
        else:
            lo = self.lo
        v = lo << P
        r0 = math.isqrt(v)
        w = self.hi << P
        r1 = math.isqrt(w)
        if r1 * r1 < w:
            r1 += 1
        return I(r0, r1)

    def __abs__(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return I(0, max(-self.lo, self.hi))

    def hull(self, o):
        return I(min(self.lo, o.lo), max(self.hi, o.hi))

    def meet(self, o):
        return I(max(self.lo, o.lo), min(self.hi, o.hi))

    def upper(self):
        return I(self.hi, self.hi)

    def lower(self):
        return I(self.lo, self.lo)

    def mag(self):
        return I(max(-self.lo, self.hi), max(-self.lo, self.hi))

    def pm(self):
        m = max(-self.lo, self.hi)
        return I(-m, m)

    def contains(self, o):
        o = cv(o)
        return self.lo <= o.lo and o.hi <= self.hi

    def width_float(self):
        return _tofloat(self.hi - self.lo)

    def gt0(self):
        return self.lo > 0

    def lt0(self):
        return self.hi < 0

    def maxi(self, o):
        return I(max(self.lo, o.lo), max(self.hi, o.hi))

    def mini(self, o):
        return I(min(self.lo, o.lo), min(self.hi, o.hi))

def _tofloat(v):
    return float(Fraction(v, ONE))

def cv(x):
    """convert int / Fraction / I to I (exact for ints, outward for fractions)"""
    if isinstance(x, I):
        return x
    if isinstance(x, int):
        return I(x << P, x << P)
    if isinstance(x, Fraction):
        n, d = (x.numerator, x.denominator)
        v = n << P
        return I(v // d, -(-v // d))
    if isinstance(x, float):
        raise TypeError('floats are not allowed in rigorous arithmetic')
    raise TypeError(type(x))

def frac(n, d=1):
    return cv(Fraction(n, d))

def lt(x, y):
    """certainly x < y"""
    return cv(x).hi < cv(y).lo

def le(x, y):
    return cv(x).hi <= cv(y).lo

def gt(x, y):
    return cv(x).lo > cv(y).hi

def hullall(xs):
    xs = list(xs)
    lo = min((x.lo for x in xs))
    hi = max((x.hi for x in xs))
    return I(lo, hi)

def upper_frac(x):
    """a Fraction >= every point of x"""
    return Fraction(x.hi, ONE)

def lower_frac(x):
    return Fraction(x.lo, ONE)

def _atan_inv_int(m):
    """enclosure of atan(1/m) for an integer m >= 2 by the alternating series"""
    x = frac(1, m)
    x2 = x * x
    term = x
    s = I(0, 0)
    k = 0
    while True:
        t = term.divint(2 * k + 1)
        if k % 2 == 0:
            s = s + t
        else:
            s = s - t
        term = term * x2
        k += 1
        if term.hi < 4:
            tail = term.divint(2 * k + 1)
            return s + I(-tail.hi, tail.hi)

def _make_pi():
    p = _atan_inv_int(5) * 16 - _atan_inv_int(239) * 4
    return I(p.lo - 8, p.hi + 8)
PI = _make_pi()
TWO_PI = PI * 2
HALF_PI = PI.divint(2)

def _atan_small(x):
    """atan on a narrow interval x with |x| <= 1/16: series sum_{j} (-1)^j x^{2j+1}/(2j+1), alternating, remainder bounded
    by the first omitted term (valid for |x| < 1); the series is evaluated on the interval, which is an enclosure"""
    x2 = x.sqr()
    term = x
    s = I(0, 0)
    k = 0
    while True:
        t = term.divint(2 * k + 1)
        s = s + t if k % 2 == 0 else s - t
        term = term * x2
        k += 1
        m = max(-term.lo, term.hi)
        if m < 4:
            tail = m // (2 * k + 1) + 2
            return I(s.lo - tail, s.hi + tail)

def atan(x):
    """enclosure of arctan on an interval x (arctan is increasing: endpoints are treated separately)"""
    x = cv(x)
    if x.lo == x.hi:
        return _atan_point(x.lo)
    a, b = (_atan_point(x.lo), _atan_point(x.hi))
    return I(a.lo, b.hi)

def _atan_point(v):
    """arctan(v * 2^-P) enclosed"""
    if v < 0:
        return -_atan_point(-v)
    if v == 0:
        return I(0, 0)
    x = I(v, v)
    if v > ONE:
        return HALF_PI - _atan_point_iv(1 / x)
    return _atan_point_iv(x)

def _atan_point_iv(x):
    """x a narrow interval in [0, 1]: four halvings atan(x) = 2 atan(x/(1+sqrt(1+x^2))) then the series"""
    k = 0
    while x.hi > ONE >> 4:
        x = x / (1 + (1 + x.sqr()).sqrt())
        k += 1
    r = _atan_small(x)
    return r * (1 << k)

def acos_frac(c):
    """enclosure of arccos(c) for a Fraction (or I point) c in (-1, 1): arccos c = 2 atan(sqrt((1-c)/(1+c)))"""
    c = cv(c)
    if c.lo == c.hi:
        return _acos_pt(c)
    return I(_acos_pt(c.upper()).lo, _acos_pt(c.lower()).hi)

def _acos_pt(c):
    r = ((1 - c) / (1 + c)).sqrt()
    return atan(r) * 2

def binom_frac(a, k):
    """generalised binomial coefficient binom(a, k) for Fraction a"""
    r = Fraction(1)
    for i in range(k):
        r = r * (a - i) / (i + 1)
    return r
