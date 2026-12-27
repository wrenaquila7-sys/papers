"""Speed only: the interval sum, difference and product of iv.py with the common case (both operands intervals) tested first.
The formulas are those of iv.py; self_test compares the results with the original methods on random operands (equal integers)."""
import iv
from iv import I, P
_mul, _add, _sub = I.__mul__, I.__add__, I.__sub__
_new = I.__new__


def _mk(lo, hi):
    r = _new(I)
    r.lo = lo
    r.hi = hi
    return r


def mul(self, o):
    if o.__class__ is I:
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        if a >= 0:
            if c >= 0:
                lo, hi = a * c, b * d
            elif d <= 0:
                lo, hi = b * c, a * d
            else:
                lo, hi = b * c, b * d
        elif b <= 0:
            if c >= 0:
                lo, hi = a * d, b * c
            elif d <= 0:
                lo, hi = b * d, a * c
            else:
                lo, hi = a * d, a * c
        elif c >= 0:
            lo, hi = a * d, b * d
        elif d <= 0:
            lo, hi = b * c, a * c
        else:
            lo, hi = min(a * d, b * c), max(a * c, b * d)
        return _mk(lo >> P, -(-hi >> P))
    return _mul(self, o)


def add(self, o):
    if o.__class__ is I:
        return _mk(self.lo + o.lo, self.hi + o.hi)
    return _add(self, o)


def sub(self, o):
    if o.__class__ is I:
        return _mk(self.lo - o.hi, self.hi - o.lo)
    return _sub(self, o)


def install():
    I.__mul__ = I.__rmul__ = mul
    I.__add__ = I.__radd__ = add
    I.__sub__ = sub


def self_test(log=print, N=20000):
    import random
    from fractions import Fraction as F
    rnd = random.Random(3)

    def rv():
        e = rnd.choice((1 << 40, 1 << 120, 1 << 200, 1 << 230))
        a, b = rnd.randint(-e, e), rnd.randint(-e, e)
        if rnd.random() < 0.1:
            a = 0
        return I(min(a, b), max(a, b))
    for _ in range(N):
        x, y = rv(), rv()
        for f, g in ((mul, _mul), (add, _add), (sub, _sub)):
            u, v = f(x, y), g(x, y)
            assert (u.lo, u.hi) == (v.lo, v.hi)
            # the exact endpoints products lie inside
        u = mul(x, y)
        for p in (x.lo, x.hi):
            for q in (y.lo, y.hi):
                assert (u.lo << P) <= p * q <= (u.hi << P)
    for o in (3, -7, F(5, 3), F(-2, 7)):
        x = rv()
        u, v = mul(x, o), _mul(x, o)
        assert (u.lo, u.hi) == (v.lo, v.hi)
    log('   fast interval operations: equal to iv.py on %d random pairs' % N)
