"""Orthant moments of a regular Gaussian weight by the integration by parts (19) of the paper, with S_0 and S_1 kept apart.

M_j(k) = int_{S_j^(m)} xi^k exp(-xi^T G xi/2) dxi, G = mu Id + (1-mu) 1 1^T in dimension m = len(k).  The base values and their
jets come from the paper's modules moments.py / orth.py (Schlafli ODE).  S_1 moments are computed only where they are asked for
(degrees 4 and 6), which is why the two orthant types have separate caches here."""
from iv import I, cv
from jets import Jet


class Rec:
    def __init__(self, n, mu, base):
        self.n, self.mu, self.base = n, mu, base
        self.omu = 1 - mu
        self.zero, self.one = mu * 0, mu * 0 + 1
        self.den = {}
        self.c0, self.c1 = {}, {}

    def _den(self, m):
        d = self.den.get(m)
        if d is None:
            d = self.den[m] = self.mu + self.omu * m
        return d

    @staticmethod
    def _groups(kap):
        """kap sorted decreasingly with kap[0] > 0: lower the first exponent; list of (value v, index of one such entry, multiplicity, is the first)"""
        k = list(kap)
        k[0] -= 1
        g = {}
        for i, v in enumerate(k):
            g.setdefault(v, []).append(i)
        return k, [(v, idx[0], len(idx), 0 in idx) for v, idx in g.items()]

    def M0(self, kap):
        r = self.c0.get(kap)
        if r is not None:
            return r
        m = len(kap)
        if m == 0:
            r = self.one
        elif kap[0] == 0:
            r = self.base[m][0]
        else:
            k, gs = self._groups(kap)
            tot = first = None
            for v, i, mult, isf in gs:
                if v > 0:
                    kk = list(k)
                    kk[i] -= 1
                    x = self.M0(tuple(sorted(kk, reverse=True))) * v
                else:
                    x = self.M0(tuple(sorted(k[:i] + k[i + 1:], reverse=True)))
                t = x * mult if mult > 1 else x
                tot = t if tot is None else tot + t
                if isf:
                    first = x
            r = (first - self.omu * (tot / self._den(m))) / self.mu
        self.c0[kap] = r
        return r

    def M1(self, kap):
        r = self.c1.get(kap)
        if r is not None:
            return r
        m = len(kap)
        if m == 0:
            r = self.zero
        elif kap[0] == 0:
            r = self.base[m][1]
        else:
            k, gs = self._groups(kap)
            tot = first = None
            for v, i, mult, isf in gs:
                if v > 0:
                    kk = list(k)
                    kk[i] -= 1
                    x = self.M1(tuple(sorted(kk, reverse=True))) * v
                else:
                    kk = tuple(sorted(k[:i] + k[i + 1:], reverse=True))
                    x = self.M1(kk) - self.M0(kk)
                t = x * mult if mult > 1 else x
                tot = t if tot is None else tot + t
                if isf:
                    first = x
            r = (first - self.omu * (tot / self._den(m))) / self.mu
        self.c1[kap] = r
        return r

    def pad(self, p):
        return tuple(p) + (0,) * (self.n - len(p))

    def m0(self, p):
        return self.M0(self.pad(p))

    def m1(self, p):
        return self.M1(self.pad(p))
