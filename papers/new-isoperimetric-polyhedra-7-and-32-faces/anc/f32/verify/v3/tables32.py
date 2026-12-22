import numpy as np
from ia import IV, J, _dn, _up
from rmq2 import RMQ2

class NUTable:

    def __init__(self, th_knots, s_knots, numer, denom):
        TH = np.array([float(v) for v in th_knots], np.float64)
        SK = np.array([float(v) for v in s_knots], np.float64)
        N = np.array(numer, dtype=object)
        Ni = np.array([[int(v) for v in row] for row in numer], dtype=np.int64)
        assert Ni.shape == (len(TH), len(SK))
        assert denom & denom - 1 == 0
        assert SK[0] == 0.0 and np.all(np.diff(SK) > 0) and np.all(np.diff(TH) > 0)
        self.adm_zero = bool(np.all(Ni[:, 0] == 0))
        self.adm_mono = bool(np.all(np.diff(Ni, axis=1) >= 0))
        assert self.adm_zero and self.adm_mono, 'table not admissible'
        full = np.concatenate([-Ni[:, :0:-1], Ni], axis=1)
        self.SF = np.concatenate([-SK[:0:-1], SK])
        assert np.all(np.diff(self.SF) > 0)
        assert np.all(full + full[:, ::-1] == 0)
        assert np.all(np.abs(full) < 2 ** 52)
        self.G = full.astype(np.float64) / denom
        assert np.all(self.G * denom == full)
        self.TH = TH
        self.NT, self.M = self.G.shape
        dth = TH[1:] - TH[:-1]
        ds = self.SF[1:] - self.SF[:-1]
        self.dth = IV(_dn(dth), _up(dth))
        self.ds = IV(_dn(ds), _up(ds))
        assert np.all(self.dth.lo > 0) and np.all(self.ds.lo > 0)
        dG_t = self.G[1:, :] - self.G[:-1, :]
        dG_s = self.G[:, 1:] - self.G[:, :-1]
        assert np.all(self.G[:-1, :] + dG_t == self.G[1:, :]) and np.all(self.G[:, :-1] + dG_s == self.G[:, 1:])
        St = IV(dG_t) / IV(self.dth.lo[:, None], self.dth.hi[:, None])
        Ss = IV(dG_s) / IV(self.ds.lo[None, :], self.ds.hi[None, :])
        self.rG = RMQ2(self.G)
        self.rSt_lo, self.rSt_hi = (RMQ2(St.lo), RMQ2(St.hi))
        self.rSs_lo, self.rSs_hi = (RMQ2(Ss.lo), RMQ2(Ss.hi))
        self.clip_hits = 0

    def _cells(self, th, s):
        tl = np.clip(th.lo, self.TH[0], self.TH[-1])
        thh = np.clip(th.hi, self.TH[0], self.TH[-1])
        sl = np.clip(s.lo, self.SF[0], self.SF[-1])
        sh = np.clip(s.hi, self.SF[0], self.SF[-1])
        cl = (th.lo < self.TH[0]) | (th.hi > self.TH[-1]) | (s.lo < self.SF[0]) | (s.hi > self.SF[-1])
        self.clip_hits += int(np.sum(cl))
        i0 = np.clip(np.searchsorted(self.TH, tl, side='right') - 1, 0, self.NT - 2)
        i1 = np.clip(np.searchsorted(self.TH, thh, side='right') - 1, 0, self.NT - 2)
        j0 = np.clip(np.searchsorted(self.SF, sl, side='right') - 1, 0, self.M - 2)
        j1 = np.clip(np.searchsorted(self.SF, sh, side='right') - 1, 0, self.M - 2)
        return (IV(tl, thh), IV(sl, sh), i0, i1, j0, j1, cl)

    def value(self, th, s):
        thc, sc, i0, i1, j0, j1, cl = self._cells(th, s)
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
                ft = (thc - IV(self.TH[ii])) / IV(self.dth.lo[ii], self.dth.hi[ii])
                fs = (sc - IV(self.SF[jj])) / IV(self.ds.lo[jj], self.ds.hi[jj])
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
        return IV(np.where(small, blo, mn), np.where(small, bhi, mx))

    def slopes(self, th, s):
        thc, sc, i0, i1, j0, j1, cl = self._cells(th, s)
        tmn, _ = self.rSt_lo.query(i0, i1, j0, j1 + 1)
        _, tmx = self.rSt_hi.query(i0, i1, j0, j1 + 1)
        smn, _ = self.rSs_lo.query(i0, i1 + 1, j0, j1)
        _, smx = self.rSs_hi.query(i0, i1 + 1, j0, j1)
        tmn = np.where(cl, np.minimum(tmn, 0), tmn)
        tmx = np.where(cl, np.maximum(tmx, 0), tmx)
        smn = np.where(cl, np.minimum(smn, 0), smn)
        smx = np.where(cl, np.maximum(smx, 0), smx)
        return (IV(tmn, tmx), IV(smn, smx))

    def F(self, th, s, sign=1):
        assert sign == 1
        if isinstance(th, J):
            val = self.value(th.v, s.v)
            Ht, Hs = self.slopes(th.v, s.v)
            return J(val, [Ht * th.g[i] + Hs * s.g[i] for i in range(len(th.g))], None)
        return self.value(th, s)

    def zero_on(self, th, s):
        thc, sc, i0, i1, j0, j1, cl = self._cells(th, s)
        mn, mx = self.rG.query(i0, i1 + 1, j0, j1 + 1)
        return (mn == 0) & (mx == 0) & ~cl

    def point(self, th, s):
        a = np.abs(s)
        t = np.clip(th, self.TH[0], self.TH[-1])
        a = np.clip(a, 0, self.SF[-1])
        i = np.clip(np.searchsorted(self.TH, t, side='right') - 1, 0, self.NT - 2)
        j = np.clip(np.searchsorted(self.SF, a, side='right') - 1, 0, self.M - 2)
        ft = (t - self.TH[i]) / (self.TH[i + 1] - self.TH[i])
        fs = (a - self.SF[j]) / (self.SF[j + 1] - self.SF[j])
        G = self.G
        v = (1 - ft) * (1 - fs) * G[i, j] + ft * (1 - fs) * G[i + 1, j] + (1 - ft) * fs * G[i, j + 1] + ft * fs * G[i + 1, j + 1]
        return np.sign(s) * v
