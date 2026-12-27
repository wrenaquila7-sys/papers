"""Gaussian measures Q0(k, a), N(k, a) of regular cones for k = n, n-2, ... only (the Schlafli relation couples k with k-2), by the method of the
paper's orth.py: Taylor series around a chain of centres, tails from Cauchy's estimate.  Used for the extension at larger n.
cache=PATH stores the coefficients (exploration only; the certificates are run without a cache)."""
from fractions import Fraction as F
import os
import pickle
from iv import I, cv, frac, PI
from orth import _series_theta
from orth2 import Fam2


class CentreP:
    def __init__(self, c, R, ks, J, y0, z0):
        self.c, self.R, self.J = c, R, J
        zero = I(0, 0)
        if ks[0] == 0:
            ys, zs, Y, Z = {0: [cv(1)] + [zero] * J}, {0: [zero] * (J + 1)}, {0: cv(1)}, {0: zero}
        else:
            ys, zs, Y, Z = {1: [frac(1, 2)] + [zero] * J}, {1: [cv(1)] + [zero] * J}, {1: frac(1, 2)}, {1: cv(1)}
        for k in ks[1:]:
            th, T = _series_theta(k, c, R, J)
            kap = cv(F(k * (k - 1), 4)) / PI * R
            ya, za = ys[k - 2], zs[k - 2]
            yk, zk = [y0[k]], [z0[k]]
            for j in range(J):
                ay = az = zero
                for i in range(j + 1):
                    t = th[j - i]
                    ay = ay + ya[i] * t
                    az = az + za[i] * t
                yk.append(ay * kap / (j + 1))
                zk.append(az * kap / (j + 1))
            ys[k], zs[k] = yk, zk
            Y[k] = (y0[k].mag() + kap * T * Y[k - 2]).upper()
            Z[k] = (z0[k].mag() + kap * T * Z[k - 2]).upper()
        self.ys, self.zs, self.Y, self.Z = ys, zs, Y, Z


class FamP(Fam2):
    def __init__(self, n, a_bot, a_top, J, cache=None):
        self.kmax, self.J = n, J
        self.ks = list(range(n % 2, n + 1, 2))
        self.c2, self.cq, self._pt = {}, {}, {}
        if cache and os.path.exists(cache):
            self.centres = pickle.load(open(cache, 'rb'))
            return
        sneg = F(-1, n - 1)

        def radius(c):
            return F(int(F(9, 10) * min(c - sneg, 1 - c) * 10 ** 6), 10 ** 6)
        y0 = {k: cv(F(1, 2 ** k)) for k in self.ks}
        z0 = {k: cv(F(k, 2 ** (k - 1))) if k else I(0, 0) for k in self.ks}
        first = CentreP(F(0), radius(F(0)), self.ks, J, y0, z0)
        self.centres = [first]
        for direction, target in ((1, a_top), (-1, a_bot)):
            cur = first
            while (direction > 0 and cur.c + cur.R / 4 < target) or (direction < 0 and cur.c - cur.R / 4 > target):
                step = cur.R / 2
                nc = cur.c + direction * F(int(step * 10 ** 6), 10 ** 6)
                u = (nc - cur.c) / cur.R
                rho = abs(u)
                assert rho <= F(1, 2)
                ui, tf = cv(u), cv(rho) ** (J + 1) / cv(1 - rho)
                ny = {k: self._horner(cur.ys[k], ui, cur.Y[k], tf) for k in self.ks}
                nz = {k: self._horner(cur.zs[k], ui, cur.Z[k], tf) for k in self.ks}
                cur = CentreP(nc, radius(nc), self.ks, J, ny, nz)
                self.centres.append(cur)
        if cache:
            pickle.dump(self.centres, open(cache, 'wb'))
