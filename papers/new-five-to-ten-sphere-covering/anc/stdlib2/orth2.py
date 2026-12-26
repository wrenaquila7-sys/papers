"""The paper's Family (orth.py) with lazy evaluation: only the dimension asked for is evaluated at a point.  Same series, same tails."""
from fractions import Fraction as F
from iv import I, cv
from orth import Family


class Fam2(Family):
    def __init__(self, *a, **k):
        Family.__init__(self, *a, **k)
        self.c2, self.cq = {}, {}
        self._pt = {}

    def _setup(self, a):
        r = self._pt.get(a)
        if r is None:
            C = min(self.centres, key=lambda C: abs(a - C.c) / C.R)
            u = (a - C.c) / C.R
            rho = abs(u)
            assert rho <= F(3, 5), ('point outside the family', float(a), float(rho))
            r = self._pt[a] = (C, cv(u), cv(rho) ** (C.J + 1) / cv(1 - rho))
        return r

    @staticmethod
    def _horner(coeffs, ui, B, tailf):
        acc = I(0, 0)
        for x in reversed(coeffs):
            acc = acc * ui + x
        e = (B * tailf).hi
        return I(acc.lo - e, acc.hi + e)

    def Q1(self, k, a):
        a = F(a)
        r = self.cq.get((k, a))
        if r is None:
            C, ui, tf = self._setup(a)
            r = self.cq[k, a] = self._horner(C.ys[k], ui, C.Y[k], tf)
        return r

    def QN(self, k, a):
        a = F(a)
        r = self.c2.get((k, a))
        if r is None:
            C, ui, tf = self._setup(a)
            r = self.c2[k, a] = (self.Q1(k, a), self._horner(C.zs[k], ui, C.Z[k], tf))
        return r

    def Q_only(self, a, ms):
        a = F(a)
        C, ui, tf = self._setup(a)
        out = {m: self._horner(C.ys[m], ui, C.Y[m], tf) for m in ms}
        del self._pt[a]
        return out
