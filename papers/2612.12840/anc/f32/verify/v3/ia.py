import math
import numpy as np
INF = np.inf
_dn = lambda x: np.nextafter(x, -INF)
_up = lambda x: np.nextafter(x, INF)

class IV:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        lo = np.asarray(lo, dtype=np.float64)
        self.lo = lo
        self.hi = lo if hi is None else np.asarray(hi, dtype=np.float64)

    @staticmethod
    def c(x):
        return x if isinstance(x, IV) else IV(np.float64(x), np.float64(x))

    def __repr__(self):
        return 'IV(%s, %s)' % (self.lo, self.hi)

    def width(self):
        return self.hi - self.lo

    def mid(self):
        return 0.5 * (self.lo + self.hi)

    def __getitem__(self, k):
        return IV(self.lo[k], self.hi[k])

    def contains(self, x):
        return (self.lo <= x) & (x <= self.hi)

    def __neg__(a):
        return IV(-a.hi, -a.lo)

    def __add__(a, b):
        if type(b).__name__ == 'J':
            return NotImplemented
        b = IV.c(b)
        return IV(_dn(a.lo + b.lo), _up(a.hi + b.hi))
    __radd__ = __add__

    def __sub__(a, b):
        if type(b).__name__ == 'J':
            return NotImplemented
        b = IV.c(b)
        return IV(_dn(a.lo - b.hi), _up(a.hi - b.lo))

    def __rsub__(a, b):
        if type(b).__name__ == 'J':
            return NotImplemented
        return IV.c(b) - a

    def __mul__(a, b):
        if type(b).__name__ == 'J':
            return NotImplemented
        if not isinstance(b, IV):
            b = np.float64(b)
            if b >= 0:
                return IV(_dn(a.lo * b), _up(a.hi * b))
            return IV(_dn(a.hi * b), _up(a.lo * b))
        p1, p2, p3, p4 = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return IV(_dn(lo), _up(hi))
    __rmul__ = __mul__

    def recip(a):
        bad = (a.lo <= 0) & (a.hi >= 0)
        with np.errstate(divide='ignore', invalid='ignore'):
            lo = np.where(bad, -INF, _dn(1.0 / a.hi))
            hi = np.where(bad, INF, _up(1.0 / a.lo))
        return IV(lo, hi)

    def __truediv__(a, b):
        if type(b).__name__ == 'J':
            return NotImplemented
        if not isinstance(b, IV):
            b = np.float64(b)
            assert b != 0
            if b > 0:
                return IV(_dn(a.lo / b), _up(a.hi / b))
            return IV(_dn(a.hi / b), _up(a.lo / b))
        return a * b.recip()

    def __rtruediv__(a, b):
        return IV.c(b) * a.recip()

    def sqr(a):
        l2, h2 = (a.lo * a.lo, a.hi * a.hi)
        lo = np.where(a.lo >= 0, l2, np.where(a.hi <= 0, h2, 0.0))
        hi = np.where(a.lo >= 0, h2, np.where(a.hi <= 0, l2, np.maximum(l2, h2)))
        return IV(np.where(lo > 0, _dn(lo), 0.0), _up(hi))

    def sqrt(a):
        lo = np.maximum(_dn(np.sqrt(np.maximum(a.lo, 0.0))), 0.0)
        with np.errstate(invalid='ignore'):
            hi = _up(np.sqrt(np.where(a.hi >= 0, a.hi, np.nan)))
        return IV(lo, hi)

    def hull(a, b):
        return IV(np.minimum(a.lo, b.lo), np.maximum(a.hi, b.hi))

    @staticmethod
    def where(m, a, b):
        a, b = (IV.c(a), IV.c(b))
        return IV(np.where(m, a.lo, b.lo), np.where(m, a.hi, b.hi))
PI = IV(np.float64(math.pi), _up(np.float64(math.pi)))
assert PI.lo < PI.hi
HALF_PI = PI * 0.5
TWO_PI = PI * 2.0

def _recip_fact(n):
    from fractions import Fraction
    v = 1 / math.factorial(n)
    lo, hi = (_dn(np.float64(v)), _up(np.float64(v)))
    assert Fraction(float(lo)) <= Fraction(1, math.factorial(n)) <= Fraction(float(hi))
    return IV(lo, hi)
_SIN_K = 13
_SIN_C = [_recip_fact(2 * k + 1) for k in range(_SIN_K + 1)]
_COS_C = [_recip_fact(2 * k) for k in range(_SIN_K + 1)]
_SIN_R = _recip_fact(2 * _SIN_K + 3)
_COS_R = _recip_fact(2 * _SIN_K + 2)

def _pow(a, n):
    r = IV.c(1.0) if not isinstance(a, IV) else IV(np.ones_like(a.lo))
    for _ in range(n):
        r = r * a
    return r

def _sin_small(x):
    assert np.all(x.lo <= x.hi), 'inverted interval'
    x2 = x.sqr()
    p = IV(np.full_like(x.lo, _SIN_C[_SIN_K].lo), np.full_like(x.lo, _SIN_C[_SIN_K].hi))
    for k in range(_SIN_K - 1, -1, -1):
        p = _SIN_C[k] - x2 * p
    s = x * p
    ax = IV(np.maximum(np.abs(x.lo), np.abs(x.hi)))
    r = _pow(ax, 2 * _SIN_K + 3).hi * _SIN_R.hi
    r = _up(r)
    return IV(_dn(s.lo - r), _up(s.hi + r))

def _cos_small(x):
    assert np.all(x.lo <= x.hi), 'inverted interval'
    x2 = x.sqr()
    p = IV(np.full_like(x.lo, _COS_C[_SIN_K].lo), np.full_like(x.lo, _COS_C[_SIN_K].hi))
    for k in range(_SIN_K - 1, -1, -1):
        p = _COS_C[k] - x2 * p
    ax = IV(np.maximum(np.abs(x.lo), np.abs(x.hi)))
    r = _up(_pow(ax, 2 * _SIN_K + 2).hi * _COS_R.hi)
    return IV(_dn(p.lo - r), _up(p.hi + r))
_HP_SAFE = 1.5707963267948

def _sin_pt(x):
    x = np.asarray(x, np.float64)
    assert np.all(x >= -_HP_SAFE) and np.all(x <= math.pi + 1e-09), 'sin argument out of the supported range'
    X = IV(x)
    small = x <= _HP_SAFE
    a = _sin_small(IV(np.where(small, x, 0.0)))
    y = PI - IV(np.where(small, 0.0, x))
    b = _sin_small(y)
    return IV.where(small, a, b)

def _cos_pt(x):
    x = np.asarray(x, np.float64)
    assert np.all(x >= -_HP_SAFE) and np.all(x <= math.pi + 1e-09), 'cos argument out of the supported range'
    small = np.abs(x) <= _HP_SAFE
    a = _cos_small(IV(np.where(small, x, 0.0)))
    y = PI - IV(np.where(small, 0.0, x))
    b = -_cos_small(y)
    return IV.where(small, a, b)

def sin(X):
    if not isinstance(X, IV):
        return _sin_pt(X)
    sl, sh = (_sin_pt(X.lo), _sin_pt(X.hi))
    inc = X.hi <= _HP_SAFE
    dec = X.lo >= 1.5707963267949
    lo = np.where(inc, sl.lo, np.where(dec, sh.lo, np.minimum(sl.lo, sh.lo)))
    hi = np.where(inc, sh.hi, np.where(dec, sl.hi, 1.0))
    return IV(lo, np.minimum(hi, 1.0))

def cos(X):
    if not isinstance(X, IV):
        return _cos_pt(X)
    cl, ch = (_cos_pt(X.lo), _cos_pt(X.hi))
    dec = X.lo >= 0
    inc = X.hi <= 0
    lo = np.where(dec, ch.lo, np.where(inc, cl.lo, np.minimum(cl.lo, ch.lo)))
    hi = np.where(dec, cl.hi, np.where(inc, ch.hi, 1.0))
    return IV(np.maximum(lo, -1.0), np.minimum(hi, 1.0))
_AT_K = 12
_AT_C = [IV(_dn(1.0 / (2 * k + 1)), _up(1.0 / (2 * k + 1))) for k in range(_AT_K + 1)]

def _atan_unit(z):
    for _ in range(2):
        z = z / (1.0 + (1.0 + z.sqr()).sqrt())
    assert np.all(z.hi < 0.2)
    z2 = z.sqr()
    p = IV(np.full_like(z.lo, _AT_C[_AT_K].lo), np.full_like(z.lo, _AT_C[_AT_K].hi))
    for k in range(_AT_K - 1, -1, -1):
        p = _AT_C[k] - z2 * p
    s = z * p
    r = _up(_pow(IV(z.hi), 2 * _AT_K + 3).hi / (2 * _AT_K + 3))
    s = IV(_dn(s.lo - r), _up(s.hi + r))
    return s * 4.0

def _atan_pt(y):
    y = np.asarray(y, np.float64)
    a = np.abs(y)
    big = a > 1.0
    zin = IV(np.where(big, 1.0, a))
    t_small = _atan_unit(zin)
    zr = IV(np.where(big, a, 1.0)).recip()
    zr = IV(np.maximum(zr.lo, 0.0), np.minimum(zr.hi, 1.0))
    t_big = HALF_PI - _atan_unit(zr)
    t = IV.where(big, t_big, t_small)
    neg = y < 0
    return IV(np.where(neg, -t.hi, t.lo), np.where(neg, -t.lo, t.hi))

def atan(X):
    if not isinstance(X, IV):
        return _atan_pt(X)
    lo = _atan_pt(np.where(np.isfinite(X.lo), X.lo, -1e+300)).lo
    hi = _atan_pt(np.where(np.isfinite(X.hi), X.hi, 1e+300)).hi
    lo = np.where(np.isfinite(X.lo), lo, -HALF_PI.hi)
    hi = np.where(np.isfinite(X.hi), hi, HALF_PI.hi)
    return IV(lo, hi)

def sqrt(X):
    return X.sqrt()

class J:
    __slots__ = ('v', 'g', 'h')

    def __init__(self, v, g, h=None):
        self.v, self.g, self.h = (v, g, h)

    @staticmethod
    def var(X, k, n, order=1):
        z = IV(np.zeros_like(X.lo))
        o = IV(np.ones_like(X.lo))
        g = [o if i == k else z for i in range(n)]
        h = [[z for _ in range(n)] for _ in range(n)] if order >= 2 else None
        return J(X, g, h)

    def _lift(self, b):
        if isinstance(b, J):
            return b
        b = IV.c(b) if not isinstance(b, IV) else b
        z = IV(np.zeros_like(self.v.lo))
        n = len(self.g)
        return J(b, [z] * n, [[z] * n for _ in range(n)] if self.h is not None else None)

    def __neg__(a):
        return J(-a.v, [-x for x in a.g], None if a.h is None else [[-x for x in r] for r in a.h])

    def __add__(a, b):
        b = a._lift(b)
        h = None if a.h is None else [[a.h[i][j] + b.h[i][j] for j in range(len(a.g))] for i in range(len(a.g))]
        return J(a.v + b.v, [x + y for x, y in zip(a.g, b.g)], h)
    __radd__ = __add__

    def __sub__(a, b):
        return a + -a._lift(b)

    def __rsub__(a, b):
        return a._lift(b) - a

    def __mul__(a, b):
        if not isinstance(b, J):
            if not isinstance(b, IV):
                b = np.float64(b)
            return J(a.v * b, [x * b for x in a.g], None if a.h is None else [[x * b for x in r] for r in a.h])
        n = len(a.g)
        g = [a.g[i] * b.v + b.g[i] * a.v for i in range(n)]
        h = None
        if a.h is not None:
            h = [[a.h[i][j] * b.v + b.h[i][j] * a.v + a.g[i] * b.g[j] + b.g[i] * a.g[j] for j in range(n)] for i in range(n)]
        return J(a.v * b.v, g, h)
    __rmul__ = __mul__

    def unary(a, f0, f1, f2=None):
        n = len(a.g)
        g = [f1 * x for x in a.g]
        h = None
        if a.h is not None:
            h = [[f2 * a.g[i] * a.g[j] + f1 * a.h[i][j] for j in range(n)] for i in range(n)]
        return J(f0, g, h)

    def recip(a):
        r = a.v.recip()
        r2 = r.sqr()
        return a.unary(r, -r2, r2 * r * 2.0 if a.h is not None else None)

    def __truediv__(a, b):
        if not isinstance(b, J):
            if not isinstance(b, IV):
                b = np.float64(b)
                return J(a.v / b, [x / b for x in a.g], None if a.h is None else [[x / b for x in r] for r in a.h])
            return a * a._lift(b).recip()
        return a * b.recip()

    def __rtruediv__(a, b):
        return a._lift(b) * a.recip()

    def sqr(a):
        return a.unary(a.v.sqr(), a.v * 2.0, IV.c(2.0) if a.h is not None else None)

    def sqrt(a):
        s = a.v.sqrt()
        d1 = (s * 2.0).recip()
        d2 = None
        if a.h is not None:
            d2 = -(a.v * s * 4.0).recip()
        return a.unary(s, d1, d2)

    @staticmethod
    def where(m, a, b):
        n = len(a.g)
        g = [IV.where(m, a.g[i], b.g[i]) for i in range(n)]
        h = None if a.h is None else [[IV.where(m, a.h[i][j], b.h[i][j]) for j in range(n)] for i in range(n)]
        return J(IV.where(m, a.v, b.v), g, h)

def jsin(a):
    s, c = (sin(a.v), cos(a.v))
    return a.unary(s, c, -s if a.h is not None else None)

def jcos(a):
    s, c = (sin(a.v), cos(a.v))
    return a.unary(c, -s, -c if a.h is not None else None)

def jatan(a):
    d = (1.0 + a.v.sqr()).recip()
    d2 = None
    if a.h is not None:
        d2 = -(a.v * d.sqr()) * 2.0
    return a.unary(atan(a.v), d, d2)

def gsin(x):
    return jsin(x) if isinstance(x, J) else sin(x)

def gcos(x):
    return jcos(x) if isinstance(x, J) else cos(x)

def gatan(x):
    return jatan(x) if isinstance(x, J) else atan(x)

def gsqrt(x):
    return x.sqrt()

def gsqr(x):
    return x.sqr()
