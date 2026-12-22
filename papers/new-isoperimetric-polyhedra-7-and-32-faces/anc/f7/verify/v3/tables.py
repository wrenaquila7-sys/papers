import numpy as np
from fractions import Fraction
from ia import IV, J, _dn, _up

class RMQ2:

    def __init__(self, A):
        A = np.asarray(A, np.float64)
        self.shape = A.shape
        self.mn = {}
        self.mx = {}
        nx, ny = A.shape
        kx = 0
        base_mn, base_mx = (A, A)
        while 1 << kx <= nx:
            ky = 0
            mn, mx = (base_mn, base_mx)
            while 1 << ky <= ny:
                self.mn[kx, ky] = mn
                self.mx[kx, ky] = mx
                h = 1 << ky
                if 1 << ky + 1 > ny:
                    break
                mn = np.minimum(mn[:, :-h], mn[:, h:])
                mx = np.maximum(mx[:, :-h], mx[:, h:])
                ky += 1
            h = 1 << kx
            if 1 << kx + 1 > nx:
                break
            base_mn = np.minimum(base_mn[:-h, :], base_mn[h:, :])
            base_mx = np.maximum(base_mx[:-h, :], base_mx[h:, :])
            kx += 1

    @staticmethod
    def _lg(n):
        return np.floor(np.log2(np.maximum(n, 1))).astype(int)

    def query(self, i0, i1, j0, j1):
        i0, i1, j0, j1 = [np.asarray(v, int) for v in (i0, i1, j0, j1)]
        kx = self._lg(i1 - i0 + 1)
        ky = self._lg(j1 - j0 + 1)
        mn = np.full(i0.shape, np.inf)
        mx = np.full(i0.shape, -np.inf)
        for a in np.unique(kx):
            for b in np.unique(ky):
                m = (kx == a) & (ky == b)
                if not m.any():
                    continue
                Mn, Mx = (self.mn[a, b], self.mx[a, b])
                ia_, ib_ = (i0[m], i1[m] - (1 << a) + 1)
                ja_, jb_ = (j0[m], j1[m] - (1 << b) + 1)
                mn[m] = np.minimum(np.minimum(Mn[ia_, ja_], Mn[ia_, jb_]), np.minimum(Mn[ib_, ja_], Mn[ib_, jb_]))
                mx[m] = np.maximum(np.maximum(Mx[ia_, ja_], Mx[ia_, jb_]), np.maximum(Mx[ib_, ja_], Mx[ib_, jb_]))
        return (mn, mx)

class Table:

    def __init__(self, numer, denom, inv_dth, inv_ds, kind):
        N = np.array(numer, dtype=object)
        assert denom & denom - 1 == 0, 'denominator must be a power of two'
        assert all((isinstance(int(v), int) for v in N.ravel()))
        Ni = np.array([[int(v) for v in row] for row in numer], dtype=np.int64)
        self.kind = kind
        if kind == 'odd':
            assert np.all(Ni[:, 0] == 0), 'odd table: T(theta, 0) must be 0'
            full = np.concatenate([-Ni[:, :0:-1], Ni], axis=1)
            self.j0 = Ni.shape[1] - 1
        else:
            full = Ni
            assert full.shape[1] % 2 == 1
            self.j0 = (full.shape[1] - 1) // 2
        self.numer = full
        self.monotone = bool(np.all(np.diff(full, axis=1) >= 0))
        if kind == 'odd':
            self.odd_exact = bool(np.all(full + full[:, ::-1] == 0))
        assert np.all(np.abs(full) < 2 ** 52)
        self.denom = denom
        self.G = full.astype(np.float64) / denom
        assert np.all(self.G * denom == full)
        self.inv_dth, self.inv_ds = (int(inv_dth), int(inv_ds))
        self.NT, self.M = self.G.shape
        self.St = (self.G[1:, :] - self.G[:-1, :]) * self.inv_dth
        self.Ss = (self.G[:, 1:] - self.G[:, :-1]) * self.inv_ds
        assert np.all(self.St / self.inv_dth == self.G[1:, :] - self.G[:-1, :])
        self.rG, self.rSt, self.rSs = (RMQ2(self.G), RMQ2(self.St), RMQ2(self.Ss))
        self.th_max = Fraction(self.NT - 1, self.inv_dth)
        self.s_min = Fraction(-self.j0, self.inv_ds)
        self.s_max = Fraction(self.M - 1 - self.j0, self.inv_ds)
        self.clip_hits = 0

    def node_index(self, th, s):
        u = th * float(self.inv_dth)
        w = s * float(self.inv_ds) + float(self.j0)
        cl = (u.lo < 0) | (u.hi > self.NT - 1) | (w.lo < 0) | (w.hi > self.M - 1)
        self.clip_hits += int(np.sum(cl))
        u = IV(np.clip(u.lo, 0, self.NT - 1), np.clip(u.hi, 0, self.NT - 1))
        w = IV(np.clip(w.lo, 0, self.M - 1), np.clip(w.hi, 0, self.M - 1))
        return (u, w, cl)

    def cells(self, u, w):
        i0 = np.clip(np.floor(u.lo).astype(int), 0, self.NT - 2)
        i1 = np.clip(np.floor(u.hi).astype(int), 0, self.NT - 2)
        j0 = np.clip(np.floor(w.lo).astype(int), 0, self.M - 2)
        j1 = np.clip(np.floor(w.hi).astype(int), 0, self.M - 2)
        return (i0, i1, j0, j1)

    def value(self, th, s):
        u, w, cl = self.node_index(th, s)
        i0, i1, j0, j1 = self.cells(u, w)
        mn, mx = self.rG.query(i0, i1 + 1, j0, j1 + 1)
        small = (i1 - i0 <= 1) & (j1 - j0 <= 1)
        if not np.any(small):
            return IV(mn, mx)
        G = self.G
        blo = np.full(mn.shape, np.inf)
        bhi = np.full(mn.shape, -np.inf)
        for di in (0, 1):
            for dj in (0, 1):
                ii = np.minimum(i0 + di, self.NT - 2)
                jj = np.minimum(j0 + dj, self.M - 2)
                use = small & (i0 + di <= i1) & (j0 + dj <= j1)
                if not np.any(use):
                    continue
                g00, g10, g01, g11 = (G[ii, jj], G[ii + 1, jj], G[ii, jj + 1], G[ii + 1, jj + 1])
                ft = u - ii.astype(np.float64)
                fs = w - jj.astype(np.float64)
                ft = IV(np.clip(ft.lo, 0, 1), np.clip(ft.hi, 0, 1))
                fs = IV(np.clip(fs.lo, 0, 1), np.clip(fs.hi, 0, 1))
                d1 = IV(g10) - IV(g00)
                d2 = IV(g01) - IV(g00)
                d3 = IV(g11) - IV(g10) - (IV(g01) - IV(g00))
                b = IV(g00) + ft * d1 + fs * d2 + ft * fs * d3
                cmn = np.minimum(np.minimum(g00, g10), np.minimum(g01, g11))
                cmx = np.maximum(np.maximum(g00, g10), np.maximum(g01, g11))
                lo_c = np.maximum(b.lo, cmn)
                hi_c = np.minimum(b.hi, cmx)
                blo = np.where(use, np.minimum(blo, lo_c), blo)
                bhi = np.where(use, np.maximum(bhi, hi_c), bhi)
        lo = np.where(small, blo, mn)
        hi = np.where(small, bhi, mx)
        return IV(lo, hi)

    def slopes(self, th, s):
        u, w, cl = self.node_index(th, s)
        i0, i1, j0, j1 = self.cells(u, w)
        tmn, tmx = self.rSt.query(i0, i1, j0, j1 + 1)
        smn, smx = self.rSs.query(i0, i1 + 1, j0, j1)
        tmn = np.where(cl, np.minimum(tmn, 0), tmn)
        tmx = np.where(cl, np.maximum(tmx, 0), tmx)
        smn = np.where(cl, np.minimum(smn, 0), smn)
        smx = np.where(cl, np.maximum(smx, 0), smx)
        return (IV(tmn, tmx), IV(smn, smx))

    def F(self, th, s, sign):
        if isinstance(th, J):
            sp = s * float(sign)
            val = self.value(th.v, sp.v)
            Ht, Hs = self.slopes(th.v, sp.v)
            n = len(th.g)
            g = [Ht * th.g[i] + Hs * sp.g[i] for i in range(n)]
            out = J(val, g, None)
            return out * float(sign) if sign != 1 else out
        sp = s * float(sign)
        v = self.value(th, sp)
        return v * float(sign) if sign != 1 else v

    def zero_on(self, th, s):
        u, w, cl = self.node_index(th, s)
        i0, i1, j0, j1 = self.cells(u, w)
        mn, mx = self.rG.query(i0, i1 + 1, j0, j1 + 1)
        return (mn == 0) & (mx == 0) & ~cl
