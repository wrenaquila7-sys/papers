"""Part 2 with the exit-range bootstrap (extension X1): for each interval of chi the interval I of Lemma 9 is shrunk to [-tbar, 1).

For a simplex with s_T in the band, chi in the interval, eps > 0 and Psi_G <= Psi_*(s_T):
  step 0: I = [1 - 2 s_+, 1) gives eps <= R_0 and s_T - s_M <= delta_0;
  step k: eps <= R_{k-1} and boot.tbar give c_i >= -tbar_k for all exit cosines; Lemma 9 and Proposition 10 with I = [max(1-2s_+, -tbar_k), 1) give R_k, delta_k.
Each step uses only the previous one.  b_f as a function of the left end of I is a running maximum from the window to the left."""
from fractions import Fraction as F
import math
from iv import I, cv, hullall
from conc_paper import C_T
from conc2 import Mesh2, Ref, Concentration, W, ZERO, _P
import boot
Q = 4        # boxes per running-maximum step


class RefB(Ref):
    """a reference with b_f(im) for every left end im (multiples of Q)"""

    def prepare(self):
        mesh, j = self.mesh, self.j
        lo = j - W
        self.cuts = []                       # left ends, decreasing
        c = lo
        while c > self.im:
            c = max(self.im, (c - 1) // Q * Q)
            self.cuts.append(c)
        self.near = [self.rt(b) for b in [lo] + self.cuts[:-1]]       # P is smallest at the right end of each step
        self.hul = []
        r = lo
        for c in self.cuts:
            self.hul.append({k: hullall(mesh.box[i][k] for i in range(c, r)) for k in ('ell', 'L', 'k1', 'H', 'k2')})
            r = c
        self.kks = [mesh.suf[c].lower().divint(2) for c in self.cuts]

    def running(self, val, dval, ref, one_sided=False):
        """list of upper bounds of sup |f - f0|/sqrt(P) over [cuts[q], 1); one_sided: of sup (f0 - f)_+/sqrt(P)"""
        mesh, j = self.mesh, self.j
        mag = (lambda v: I(max(0, -v.lo), max(0, -v.lo))) if one_sided else (lambda v: v.mag())
        cur = (mag(val(mesh.tail) - ref) / self.sPt).upper()
        for i in range(j - W, j + W):
            cur = cur.maxi((dval(mesh.box[i]).mag() / self.scale).upper())
        lo, hi = j + W, mesh.imax
        from conc2 import BL
        for b in range(lo // BL, (hi - 1) // BL + 1):
            i0, i1 = max(lo, b * BL), min(hi, (b + 1) * BL)
            q = (mag(val(mesh.blk[b]) - ref) / self.rt(i0)).upper()
            if q.hi <= cur.hi:
                continue
            for i in range(i0, i1):
                cur = cur.maxi((mag(val(mesh.box[i]) - ref) / self.rt(i)).upper())
        out = []
        for h, nr in zip(self.hul, self.near):
            cur = cur.maxi((mag(val(h) - ref) / nr).upper())
            out.append(cur)
        return out

    def basic(self):
        self.prepare()
        self.r_ell = self.running(lambda v: v['ell'], lambda v: v['ellp'], self.l0)
        self.r_L = self.running(lambda v: v['L'], lambda v: v['Lp'], self.L0)
        self.r_k1 = self.running(lambda v: v['k1'], lambda v: v['k1p'], self.k10)
        self.r_k1m = self.running(lambda v: v['k1'], lambda v: v['k1p'], self.k10, one_sided=True)

    def TK(self, nus):
        self.r_T = self.r_K = None
        for nu in nus:
            a = self.running(lambda v: v['H'] - v['L'] * nu, lambda v: v['Hp'] - v['Lp'] * nu, self.H0 - self.L0 * nu)
            b = self.running(lambda v: v['k2'] - v['k1'] * nu, lambda v: v['k2p'] - v['k1p'] * nu, self.k20 - self.k10 * nu)
            self.r_T = a if self.r_T is None else [x.maxi(y) for x, y in zip(self.r_T, a)]
            self.r_K = b if self.r_K is None else [x.maxi(y) for x, y in zip(self.r_K, b)]

    def level(self, im):
        """index of the first cut <= im (so that the bounds there hold on [im/M, 1)); None if im lies in the window"""
        for q, c in enumerate(self.cuts):
            if c <= im:
                return q
        raise AssertionError('im below the interval of the reference')


class ConcentrationB(Concentration):
    sharp = True          # (X4): the sharper lower bound of Theta; False gives the paper's beta and sigma

    def band(self, s0, s1, iters=10, group=2, tol=0.004):
        n, mesh, reg, nchi = self.n, self.mesh, self.reg, self.nchi
        M = mesh.M
        im0 = math.floor((1 - 2 * s1) * M)
        Ncell = max(1, math.ceil((s1 - s0) * self.ncell))
        n1 = F(n, n - 1)
        refs, cells = {}, []
        dmax = 0.0
        for ic in range(Ncell):
            a, b = s0 + (s1 - s0) * ic / Ncell, s0 + (s1 - s0) * (ic + 1) / Ncell
            mm = (a + b) / 2
            j = self.nearest(float(mm))
            if j not in refs:
                refs[j] = RefB(mesh, j, im0)
                refs[j].basic()
            r = refs[j]
            key = (a, b)
            if key not in self._psi:
                self._psi[key], self._dpsi[key] = reg.psi(mm), reg.dpsi_cell(a, b)
            slope = self._dpsi[key] + r.C * r.h0 * r.h0 / (1 - I(cv(a).lo, cv(b).hi)).sqr()
            Delta_m = self._psi[key] - r.psi0 * n + r.C * (r.h0 * r.h0 / (1 - cv(mm)) - r.h0 * r.l0 * n)
            Delta = (Delta_m + slope.mag() * F(b - a, 2)).upper()
            if not Delta.gt0():
                raise AssertionError('Delta upper bound not positive')
            dmax = max(dmax, Delta.fhi())
            cells.append((r, Delta, a))
        jmin = min(refs)

        m_hi = [None]

        def stage(im, chis, eps=None):
            """(list of R bounds for the chi intervals, delta bound) with I = [im/M, 1); eps: a point >= the actual eps, used in |G| <= mu + n m + nu eps"""
            Gn = cv(n)
            if eps is not None and self.sharp:
                # |G_M| = max(1 + (n-1) m, 1 - m), m = 1 - mu in [1 - n s_+/(n-1), m_hi]
                mh = 1 + (n - 1) * max(m_hi[0], F(0)) + max(F(0), n1 * s1 - 1)
                Gn = Gn.mini(cv(mh) + self.nuN * eps).upper()
            Rp = [ZERO] * len(chis)
            disp = ZERO
            em = 0.0
            for r, Delta, a in cells:
                q = r.level(im)
                eta = (Delta / (r.kks[q] - r.C * r.lp0)).sqrt() / r.h0
                if not eta.hi < cv(1).lo:
                    raise AssertionError('eta >= 1')
                em = max(em, eta.fhi())
                loss = eta.upper()
                if self.sharp:
                    # (X5): J_i >= Pbar_i - Pbar_i^2/(4 Qc) with Qc = C h_0^2 |l_0'| and the a priori bound Pbar_i <= Delta/(1-loss)
                    Qc = -(r.C * r.h0 * r.h0 * r.lp0)
                    for _ in range(2):
                        z = Delta / (Qc * (1 - loss) * 4)
                        loss = loss.mini(z.upper())
                fac = (Delta / (1 - loss)).sqrt()
                e_ell, e_L, e_k1 = r.r_ell[q] * fac, r.r_L[q] * fac, r.r_k1[q] * fac
                if not self.sharp and not r.k10.lo > e_k1.hi:
                    raise AssertionError('kappa_{1,0} <= e_kappa')
                lam = 1 - cv(a)
                dsp = lam * ((1 + Delta / (r.C * r.h0 * 2)).sqr() - 1) + (((Delta / r.C).sqrt() + Gn.sqrt() * e_ell) / (r.l0 * n)).sqr()
                disp = disp.maxi(dsp.upper())
                if r.__dict__.get('r_T') is None:
                    continue
                e_T, e_K = r.r_T[q] * fac, r.r_K[q] * fac
                e_km = r.r_k1m[q] * fac
                q2 = r.L0 * r.l0 * (n - 2)
                if self.sharp:
                    q3 = self.nuN * self.sn2 * r.L0 * e_ell
                    eLs = self.nuN * e_L / 2
                    eL2 = eLs.sqr()
                else:
                    q1, q3 = r.k10 - e_k1, self.s2n * r.L0 * e_ell
                    eL2, eLs = e_L.sqr().divint(2), e_L / self.s2
                for t, x in enumerate(chis):
                    x2 = x.sqr()
                    S = 2 - x2 * F(n - 2, n)
                    beta = (r.k10 * S - e_km * S.sqrt() if self.sharp else q1 * S) + q2 * x2 - q3 * x
                    if not beta.gt0():
                        raise AssertionError('beta <= 0')
                    sg = (beta + eL2).sqrt() - eLs
                    if not sg.gt0():
                        raise AssertionError('sigma <= 0')
                    Rp[t] = Rp[t].maxi((e_T / sg + self.sn2 * x * e_K / (sg.sqr() * n)).upper())
            d = F(math.ceil(disp.fhi() * 10 ** 9) + 1, 10 ** 9)
            assert cv(d).lo > disp.hi
            return Rp, d, em
        self.s2, self.sn2, self.s2n, self.nuN = cv(2).sqrt(), cv(n - 2).sqrt(), cv(2 * (n - 2)).sqrt(), cv(F(2 * (n - 1), n)).sqrt()
        for r in refs.values():
            r.r_T = None
        _, d0, _ = stage(im0, [])
        m_hi[0] = 1 - n1 * (s0 - d0)         # m = 1 - mu <= 1 - n (s_- - delta)/(n-1)
        for r in refs.values():
            r.TK((n1 * (s0 - d0), n1 * s1))
        chis = [I(cv(F(t, nchi)).lo, cv(F(t + 1, nchi)).hi) for t in range(nchi)]
        R0, d0b, eta = stage(im0, chis)
        assert d0b == d0
        m_lo = 1 - n1 * s1                   # m = 1 - mu >= 1 - n s_+/(n-1)
        Rj, dj, imj = list(R0), [d0] * nchi, [im0] * nchi
        memo = {}
        for g in range(0, nchi, group):
            ids = list(range(g, min(nchi, g + group)))
            im, Rg, d = im0, [R0[t] for t in ids], d0
            if self.sharp:
                d = min(d, stage(im0, [], max(Rg, key=lambda x: x.hi))[1])
            for it in range(iters):
                eps = max(Rg, key=lambda x: x.hi)
                t = boot.tbar(eps, n, F(ids[0], nchi), F(ids[-1] + 1, nchi), m_lo, s1)
                if t is None:
                    break
                new = min(math.floor(-t * M) // Q * Q, jmin - W - Q)
                if new <= im + 8:
                    break
                try:
                    Rn, dn, _ = stage(new, [chis[t_] for t_ in ids], eps)
                except AssertionError:
                    break
                old = eps.fhi()
                im = new
                Rg = [x.mini(y) for x, y in zip(Rg, Rn)]
                d = min(d, dn)
                if max(x.fhi() for x in Rg) > (1 - tol) * old:
                    break
            for t_, x in zip(ids, Rg):
                Rj[t_], dj[t_], imj[t_] = x, d, im
        return dict(s0=s0, s1=s1, R=Rj, R0=R0, dj=dj, disp=max(dj), Delta=dmax, eta=eta, refs=sorted(refs), im=im0, imj=imj)
