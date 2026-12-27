"""Part 2 (concentration step) for bands of s, in the paper's integer interval arithmetic.

Same statements as the paper's conc.py (Lemma 9, Proposition 10, the bounds (13) and (14)), reorganised:
 * a reference c0 = j/M is prepared once per band; suprema over the mesh are first taken over blocks of BL boxes (hulls), and a block is
   opened only if its bound exceeds the current maximum.  The result is an upper bound of the supremum in either case.
 * (14) needs only b_ell, so delta_+ of the band is computed first.  In the proof of Proposition 10 the constants b_T, b_K are used at
   nu = mu = n s_M/(n-1) only, and s_T - delta <= s_M <= s_T.  So nu ranges over [n (s_- - delta_+)/(n-1), n s_+/(n-1)] (option nu_full
   restores the paper's [0, n s_+/(n-1)]).  |T_nu - T_nu,0| is convex in nu, hence the two ends suffice.
 * the exit cosines are assumed to lie in [cmin, 1) with cmin = 1 - 2 s_+ unless a larger valid cmin is passed in (used only by the
   optional bootstrap in boot.py).
Any reference gives a valid bound, so the reference of a cell of s may be chosen in floating point."""
from fractions import Fraction as F
import math
from iv import I, cv, hullall
from conc_paper import Mesh, Regular, C_T
W = 14
BL = 16
ZERO = I(0, 0)


class Mesh2(Mesh):
    """the paper's mesh with hulls over blocks of BL consecutive boxes"""

    def __init__(self, n, M, cmin, log=print):
        Mesh.__init__(self, n, M, cmin, log=log)
        self.blk = {}
        for b in range(self.imin // BL, (self.imax - 1) // BL + 1):
            ids = [i for i in range(b * BL, (b + 1) * BL) if self.imin <= i < self.imax]
            if ids:
                self.blk[b] = {k: hullall(self.box[i][k] for i in ids) for k in ('ell', 'L', 'k1', 'H', 'k2')}
        # suffix minima of psi'' over the boxes i >= im, together with the tail
        self.suf = {}
        cur = self.tail['psi2_lb'].lower()
        for i in range(self.imax - 1, self.imin - 1, -1):
            cur = cur.mini(self.box[i]['psi2'].lower())
            self.suf[i] = cur


def _P(z, psi0, C, h0, l0):
    return z['psi'] - psi0 + C * (h0 * (z['ell'] - l0) - l0 * (z['h'] - h0))


class Ref:
    """constants of a reference c0 = j/M on the interval [im/M, 1)"""

    def __init__(self, mesh, j, im):
        n, M = mesh.n, mesh.M
        self.mesh, self.j, self.im = mesh, j, im
        r = mesh.node[j]
        self.h0, self.l0, self.L0, self.k10, self.H0, self.lp0, self.pp0, self.psi0, self.k20 = (r[x] for x in ('h', 'ell', 'L', 'k1', 'H', 'ellp', 'psip', 'psi', 'k2'))
        h0, l0 = self.h0, self.l0
        self.C = C = self.pp0 / (l0 - h0 * self.lp0)
        if not (mesh.imin <= im <= j - W and j + W <= mesh.imax):
            raise AssertionError('reference outside the mesh: im=%d j=%d' % (im, j))
        self.kk = kk = mesh.suf[im].lower().divint(2)
        ok = kk.gt0() and self.lp0.lt0() and C.gt0() and self.k10.gt0() and self.L0.gt0() and l0.gt0() and h0.gt0()
        ok = ok and (self.pp0 + kk * h0 * 2).lo > (C * F(n + 1, 2 * n * n) / h0).hi
        if not ok:
            raise AssertionError('reference conditions fail at j=%d' % j)
        tl = mesh.tail
        Pt = tl['psi'] - self.psi0 + C * (h0 / n - l0)
        assert Pt.gt0(), 'tail P not positive'
        self.sPt = Pt.lower().sqrt().lower()
        p2 = l2 = None
        for i in range(j - W, j + W):
            b = mesh.box[i]
            p2 = b['psi2'].lower() if p2 is None else p2.mini(b['psi2'].lower())
            l2 = b['ell2p_formula'].lower() if l2 is None else l2.mini(b['ell2p_formula'].lower())
        if l2.lo < 0:
            l2 = ZERO                      # Lemma 6: ell'' > 0, so 0 is a lower bound
        self.scale = (p2 + C.lower() * h0.lower() * l2).lower().divint(2).sqrt().lower()
        assert self.scale.gt0()
        self._rt = {}

    def rt(self, i):
        """lower bound of sqrt(P) at the node i"""
        r = self._rt.get(i)
        if r is None:
            Pz = _P(self.mesh.node[i], self.psi0, self.C, self.h0, self.l0)
            assert Pz.gt0(), ('P not positive', i, self.j)
            r = self._rt[i] = Pz.lower().sqrt().lower()
        return r

    def sup(self, val, dval, ref):
        """upper bound of sup |f - f0|/sqrt(P) over [im/M, 1); val, dval: f and f' (in h) from a dict of enclosures; ref = f0"""
        mesh, j, im = self.mesh, self.j, self.im
        cur = ((val(mesh.tail) - ref).mag() / self.sPt).upper()
        for i in range(j - W, j + W):
            cur = cur.maxi((dval(mesh.box[i]).mag() / self.scale).upper())
        # left of the window (P decreases towards c0: nearer end i+1), right of it (nearer end i)
        for side in (0, 1):
            lo, hi = (im, j - W) if side == 0 else (j + W, mesh.imax)
            if lo >= hi:
                continue
            bs = range(lo // BL, (hi - 1) // BL + 1)
            for b in (reversed(bs) if side == 0 else bs):
                i0, i1 = max(lo, b * BL), min(hi, (b + 1) * BL)      # boxes i0 .. i1-1
                near = i1 if side == 0 else i0
                q = ((val(mesh.blk[b]) - ref).mag() / self.rt(near)).upper()
                if q.hi <= cur.hi:
                    continue
                for i in range(i0, i1):
                    near = i + 1 if side == 0 else i
                    cur = cur.maxi(((val(mesh.box[i]) - ref).mag() / self.rt(near)).upper())
        return cur

    def basic(self):
        self.b_ell = self.sup(lambda v: v['ell'], lambda v: v['ellp'], self.l0)
        self.b_L = self.sup(lambda v: v['L'], lambda v: v['Lp'], self.L0)
        self.b_k1 = self.sup(lambda v: v['k1'], lambda v: v['k1p'], self.k10)

    def TK(self, nus):
        bT = bK = ZERO
        for nu in nus:
            bT = bT.maxi(self.sup(lambda v: v['H'] - v['L'] * nu, lambda v: v['Hp'] - v['Lp'] * nu, self.H0 - self.L0 * nu))
            bK = bK.maxi(self.sup(lambda v: v['k2'] - v['k1'] * nu, lambda v: v['k2p'] - v['k1p'] * nu, self.k20 - self.k10 * nu))
        self.b_T, self.b_K = bT, bK


class Concentration:
    def __init__(self, n, mesh, reg, refstep, ncell, nchi, nu_full=False):
        self.n, self.mesh, self.reg, self.ncell, self.nchi, self.nu_full = n, mesh, reg, ncell, nchi, nu_full
        self.guess = {}
        for j in range(-(mesh.M // 4) // refstep * refstep, 4 * mesh.M // 5, refstep):
            if j >= mesh.imin + 20:
                v = mesh.node[j]
                self.guess[j] = 1 - (v['h'] / (v['ell'] * n)).mid_float()
        self.gl = sorted((g, j) for j, g in self.guess.items())
        self._psi, self._dpsi = {}, {}

    def nearest(self, s):
        import bisect
        k = bisect.bisect_left(self.gl, (s,))
        c = self.gl[max(0, k - 1):k + 1]
        return min(c, key=lambda x: abs(x[0] - s))[1]

    def band(self, s0, s1, cmin=None):
        """returns dict(R = list of nchi upper bounds (I points), disp = I point, ...) for s_T in [s0, s1]"""
        n, mesh, reg, nchi = self.n, self.mesh, self.reg, self.nchi
        M = mesh.M
        cm = 1 - 2 * s1 if cmin is None else max(cmin, 1 - 2 * s1)
        im = math.floor(cm * M)
        Ncell = max(1, math.ceil((s1 - s0) * self.ncell))
        refs, cells = {}, []
        disp = ZERO
        eta_max = 0.0
        dmax = 0.0
        for ic in range(Ncell):
            a, b = s0 + (s1 - s0) * ic / Ncell, s0 + (s1 - s0) * (ic + 1) / Ncell
            m = (a + b) / 2
            j = self.nearest(float(m))
            if j not in refs:
                refs[j] = Ref(mesh, j, im)
                refs[j].basic()
            r = refs[j]
            C, h0, l0 = r.C, r.h0, r.l0
            key = (a, b)
            if key not in self._psi:
                self._psi[key], self._dpsi[key] = reg.psi(m), reg.dpsi_cell(a, b)
            slope = self._dpsi[key] + C * h0 * h0 / (1 - I(cv(a).lo, cv(b).hi)).sqr()
            Delta_m = self._psi[key] - r.psi0 * n + C * (h0 * h0 / (1 - cv(m)) - h0 * l0 * n)
            Delta = (Delta_m + slope.mag() * F(b - a, 2)).upper()
            if not Delta.gt0():
                raise AssertionError('Delta upper bound not positive')
            eta = (Delta / (r.kk - C * r.lp0)).sqrt() / h0
            if not eta.hi < cv(1).lo:
                raise AssertionError('eta >= 1 at s=%s' % m)
            eta_max = max(eta_max, eta.fhi())
            dmax = max(dmax, Delta.fhi())
            fac = (Delta / (1 - eta)).sqrt()
            e_ell, e_L, e_k1 = r.b_ell * fac, r.b_L * fac, r.b_k1 * fac
            if not r.k10.lo > e_k1.hi:
                raise AssertionError('kappa_{1,0} <= e_kappa at s=%s' % m)
            lam = 1 - cv(a)
            dsp = lam * ((1 + Delta / (C * h0 * 2)).sqr() - 1) + (((Delta / C).sqrt() + cv(n).sqrt() * e_ell) / (l0 * n)).sqr()
            disp = disp.maxi(dsp.upper())
            cells.append((r, fac, e_ell, e_L, e_k1))
        d = F(math.ceil(disp.fhi() * 10 ** 9) + 1, 10 ** 9)
        assert cv(d).lo > disp.hi
        n1 = F(n, n - 1)
        nus = (F(0), n1 * s1) if self.nu_full else (n1 * (s0 - d), n1 * s1)
        for r in refs.values():
            r.TK(nus)
        Rp = [ZERO] * nchi
        s2, sn2, s2n = cv(2).sqrt(), cv(n - 2).sqrt(), cv(2 * (n - 2)).sqrt()
        chis = [I(cv(F(t, nchi)).lo, cv(F(t + 1, nchi)).hi) for t in range(nchi)]
        for r, fac, e_ell, e_L, e_k1 in cells:
            e_T, e_K = r.b_T * fac, r.b_K * fac
            q1, q2, q3 = (r.k10 - e_k1), r.L0 * r.l0 * (n - 2), s2n * r.L0 * e_ell
            eL2, eLs = e_L.sqr().divint(2), e_L / s2
            for t in range(nchi):
                x = chis[t]
                x2 = x.sqr()
                beta = q1 * (2 - x2 * F(n - 2, n)) + q2 * x2 - q3 * x
                if not beta.gt0():
                    raise AssertionError('beta <= 0 at chi=%d/%d' % (t, nchi))
                sg = (beta + eL2).sqrt() - eLs
                if not sg.gt0():
                    raise AssertionError('sigma <= 0')
                R = e_T / sg + sn2 * x * e_K / (sg.sqr() * n)
                Rp[t] = Rp[t].maxi(R.upper())
        return dict(s0=s0, s1=s1, R=Rp, disp=d, Delta=dmax, eta=eta_max, refs=sorted(refs), im=im)
