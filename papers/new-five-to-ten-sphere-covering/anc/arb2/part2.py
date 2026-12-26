# part2.py - concentration bounds R_+(chi), delta_+ on bands of s.
import math, time
import numpy as np
from flint import arb, fmpq, ctx
from core import *
from interp import *
from conc import *


class PsiTable:
    """rigorous local polynomials of Psi_*(s) = n + M_1(0)/M_0(0) on the cells [i/Ns, (i+1)/Ns] (numerator and denominator interpolated separately)"""

    def __init__(self, n, Ns, q=4):
        self.n, self.Ns, self.q = n, Ns, q
        self.val = {}
        self.Bs = {}
        self.fac = fmpq(n, n - 1)

    def raw(self, mu, pats1a=()):
        return moments(self.n, mu, 1 - mu, [()], [()], pats1a)

    def value(self, i):
        """(M_1(0), M_0(0)) at s = i/Ns"""
        if i not in self.val:
            m0, m1, _ = self.raw(self.fac * fmpq(i, self.Ns))
            self.val[i] = (m1[0], m0[0])
        return self.val[i]

    def bound(self, i, block=16):
        """bounds of |M_1(0)|, |M_0(0)| on {dist(mu, hull of the nodes) <= rho} for a block of cells"""
        blk = i // block
        if blk not in self.Bs:
            lo, hi = blk * block - self.q, (blk + 1) * block + self.q
            mc = self.fac * fmpq(lo + hi, 2 * self.Ns)
            half = self.fac * fmpq(hi - lo, 2 * self.Ns)
            room = self.fac - mc - half
            assert room > 0
            rho = fmpq(1, 40)
            while rho > room / 2:
                rho = rho * fmpq(3, 4)
            p0, _, pa = self.raw(mc + rho + half, [()])
            _, _, ma = self.raw(mc - rho - half, [()])
            self.Bs[blk] = ((pa[0] + ma[0]).upper(), p0[0].upper(), rho)
        return self.Bs[blk]

    def poly(self, i):
        """(coefficients in tau, remainder) of Psi_* on [i/Ns, (i+1)/Ns]"""
        q = self.q
        v = [self.value(i + k) for k in range(-q + 1, q + 1)]
        B1, B0, rho = self.bound(i)
        F0 = self.value(i)[1]
        wr = arb(self.fac * fmpq(1, self.Ns) / rho)
        fc = poly_coeffs([x[0] / F0 for x in v], q)
        dc = poly_coeffs([x[1] / F0 for x in v], q)
        rF, rD = remainder(q, B1 / F0, wr), remainder(q, B0 / F0, wr)
        low = poly_low(dc, rD)
        assert low > 0
        g, r = quot_poly(fc, dc, rF, rD, low, q)
        g[0] = g[0] + self.n
        return g, r


def chi_table(nchi):
    r = []
    for m in range(nchi):
        a, b = arb(fmpq(m, nchi)), arb(fmpq(m + 1, nchi))
        r.append((a, b, a * a, b * b))
    return r


def float_tables(E):
    idx = np.arange(E.i0, E.i1 + 1)
    F = {}
    for f in ('h', 'H', 'g', 'l', 'L', 'k1', 'k2', 'psi', 'b2'):
        F[f] = np.array([float(E.pt[i][f].mid()) for i in idx])
    F['c'] = idx / E.M
    return F


def run_part2(n, bands, M=4000, Ns=4000, refden=400, nchi=40, chi_sel=0.2, verbose=True, sample=4):
    """bands: list of (s-, s+) as fmpq with s*Ns integral.  Returns a list of dicts."""
    t0 = time.time()
    smax = max(b for a, b in bands)
    cL = 1 - 2 * smax
    E = Exit(n, cL, M)
    F = float_tables(E)
    PT = PsiTable(n, Ns)
    chis = chi_table(nchi)
    res = []
    # floating point estimate of b_f for candidate references (used only to choose c_0)
    Psi_pi = float(E.Spi)
    sub = slice(None, None, sample)
    for (sm, sp) in bands:
        ileft = int(math.floor(float((1 - 2 * sp).p) * M / float((1 - 2 * sp).q) + 1e-9))
        while fmpq(ileft, M) > 1 - 2 * sp:
            ileft -= 1
        assert ileft >= E.i0
        numax = arb(fmpq(n, n - 1) * sp)
        nuf = n / (n - 1) * float(sp.p) / float(sp.q)
        off = ileft - E.i0
        G = {k: v[off:][sub] for k, v in F.items()}
        assert (sm * Ns).q == 1 and (sp * Ns).q == 1 and M % refden == 0
        i_lo = int((sm * Ns).p)
        i_hi = int((sp * Ns).p)
        cand = {}

        def fref(j):
            """floating point constants of the reference c_0 = j/refden"""
            if j in cand:
                return cand[j]
            k = j * M // refden - E.i0
            z = {f: F[f][k] for f in F}
            h0, l0, p0 = z['h'], z['l'], z['psi']
            dp, dl = p0 / z['g'], -z['k2'] / (z['H'] * z['g'])
            C = dp / (l0 - h0 * dl)
            P = G['psi'] - p0 + C * (h0 * (G['l'] - l0) - l0 * (G['h'] - h0))
            far = np.abs(G['c'] - z['c']) > 0.02
            Pf = P[far]
            b = {}
            for f, arr, v in (('l', G['l'], l0), ('L', G['L'], z['L']), ('k1', G['k1'], z['k1']),
                              ('T0', G['H'], z['H']), ('T1', G['H'] - nuf * G['L'], z['H'] - nuf * z['L']),
                              ('K0', G['k2'], z['k2']), ('K1', G['k2'] - nuf * G['k1'], z['k2'] - nuf * z['k1'])):
                b[f] = float(np.sqrt(np.max((arr[far] - v) ** 2 / Pf)))
            psi2 = G['psi'] * G['b2'] / ((n - 1) * G['h'] * G['g'] ** 3)
            kk = float(psi2.min()) / 2
            cand[j] = dict(C=C, h0=h0, l0=l0, p0=p0, dl=dl, L0=z['L'], k10=z['k1'], b=b, k=kk)
            return cand[j]

        def fR(j, s, Psi, chi=chi_sel):
            r = fref(j)
            D = Psi - n * r['p0'] + r['C'] * (r['h0'] ** 2 / (1 - s) - n * r['h0'] * r['l0'])
            D = max(D, 1e-12) * (1 + 1e-9)
            eta = math.sqrt(D / (r['k'] - r['C'] * r['dl'])) / r['h0']
            if eta >= 0.95:
                return 1e9
            e = math.sqrt(D / (1 - eta))
            b = r['b']
            eT, eK = e * max(b['T0'], b['T1']), e * max(b['K0'], b['K1'])
            beta = (r['k10'] - e * b['k1']) * (2 - (n - 2) / n * chi * chi) + (n - 2) * r['L0'] * r['l0'] * chi * chi \
                - math.sqrt(2 * (n - 2)) * chi * r['L0'] * e * b['l']
            if beta <= 0 or r['k10'] <= e * b['k1']:
                return 1e9
            sg = math.sqrt(beta + (e * b['L']) ** 2 / 2) - e * b['L'] / math.sqrt(2)
            if sg <= 0:
                return 1e9
            return eT / sg + math.sqrt(n - 2) * chi * eK / (n * sg * sg)

        refs = {}
        Rmax = [arb(0)] * nchi
        dmax, Dmax, etamax = arb(0), arb(0), arb(0)
        jcur = None
        for i in range(i_lo, i_hi):
            co, rem = PT.poly(i)
            smq = fmpq(2 * i + 1, 2 * Ns)
            sf = float(smq.p) / float(smq.q)
            Pf = float(co[0].mid())
            if jcur is None:
                js = range(int(-0.25 * refden), int(0.8 * refden))
                vals = [(fR(j, sf, Pf), j) for j in js if ileft + 8 < j * M // refden < E.i1 - 8]
                jcur = min(vals)[1]
            else:
                while True:
                    v = [(fR(j, sf, Pf), j) for j in (jcur - 1, jcur, jcur + 1)]
                    jn = min(v)[1]
                    if jn == jcur:
                        break
                    jcur = jn
            if jcur not in refs:
                refs[jcur] = Reference(E, jcur * M // refden, ileft, numax)
            r = refs[jcur]
            h0, l0, psi0 = r.p0['h'], r.p0['l'], r.p0['psi']
            w = arb(fmpq(1, Ns))
            sm_ = arb(smq)
            Ch2 = r.C * h0 * h0
            v0 = co[0] - n * psi0 + Ch2 / (1 - sm_) - r.C * n * h0 * l0
            v1 = co[1] + Ch2 * w / (1 - sm_) ** 2
            s_r = arb(fmpq(i + 1, Ns))
            D = v0.upper() + v1.abs_upper() / 2 + (Ch2 * w * w / (1 - s_r) ** 3 / 4).upper() + rem
            for j in range(2, len(co)):
                D = D + co[j].abs_upper() * arb(fmpq(1, 2 ** j))
            D = D.upper()
            sball = arb(fmpq(i, Ns)).union(s_r)
            Rl, disp, eta = r.bounds(D, sball, chis)
            for m in range(nchi):
                if Rl[m] > Rmax[m]:
                    Rmax[m] = Rl[m]
            dmax, Dmax, etamax = max(dmax, disp), max(Dmax, D), max(etamax, eta.upper())
        res.append(dict(sm=sm, sp=sp, R=Rmax, delta=dmax, Delta=Dmax, eta=etamax, refs=sorted(refs)))
        if verbose:
            print("   s in [%.4f, %.4f]: Delta <= %.4f, eta <= %.3f, R <= %.4f (chi = 0), %.4f (chi = 1/2), %.4f (chi = 1), s - s_M <= %.4f, refs %d..%d"
                  % (float(arb(sm)), float(arb(sp)), float(Dmax), float(etamax), float(Rmax[0]), float(Rmax[nchi // 2]), float(Rmax[-1]), float(dmax),
                     min(refs), max(refs)), "[%.0f s]" % (time.time() - t0), flush=True)
    return res
