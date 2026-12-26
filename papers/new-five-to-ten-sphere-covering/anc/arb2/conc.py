# conc.py - the concentration step (Lemma 9 and Proposition 10 of the paper) in ball arithmetic.
# Functions of c = cos t (paper (5)), evaluated at the points i/M; between mesh points by the mean value theorem with the
# derivative formulas (7), which are re-derived in the comments:
#   dS_m/dc = -b^(m-1);  dh/dc = (n-1) h g/b^2;  dH/dc = n H (H-c)/b^2;  dl/dc = -(n-1) h k2/(H b^2);
#   dL/dc = L ((n H + c)/b^2 - 1/g);  d(H g/b^2)/dc = (H g/b^2)((n(H-c) + (n-1)h + 2c)/b^2 - 1/g);  dk2/dc = -H_c l - H l_c.
import math
from flint import arb, fmpq, ctx
from core import UNIT, PI, q2a

FN = ('l', 'L', 'k1', 'H', 'k2')


def S_all(mmax, c):
    """S_m(t) = int_0^t sin^m, m = 0..mmax, t = arccos c, by S_m = ((m-1) S_{m-2} - c b^(m-1))/m"""
    b = (1 - c * c).sqrt()
    S = [c.acos(), 1 - c]
    p = b                       # b^(m-1) for m = 2
    for m in range(2, mmax + 1):
        S.append(((m - 1) * S[m - 2] - c * p) / m)
        p = p * b
    return S, b


def hull(a, b):
    return a.union(b)


class Exit:
    """mesh data for one n on [cL, ct] with step 1/M; ct = 9/10"""

    def __init__(self, n, cLq, M, ctq=fmpq(9, 10)):
        self.n, self.M = n, M
        self.i0 = int(math.floor(float(cLq.p) * M / float(cLq.q) + 1e-9))
        while fmpq(self.i0, M) > cLq:
            self.i0 -= 1
        it = ctq * M
        assert it.q == 1
        self.i1 = int(it.p)
        n1 = n - 1
        So, _ = S_all(n, arb(-1) + 0)          # t = pi
        self.Spi = So[n - 2]
        self.pt = {}
        for i in range(self.i0, self.i1 + 1):
            self.pt[i] = self.point(fmpq(i, M))
        self.cells()

    def point(self, cq):
        n = self.n
        c = arb(cq)
        S, b = S_all(n - 1, c)
        b2 = 1 - c * c
        bp = b ** (n - 1)
        h = bp / ((n - 1) * S[n - 2])
        H = bp * b / (n * S[n - 1])
        g = h - c
        l = h - (n - 1) * c * h / (n * H)
        Hgb = H * g / b2
        L = Hgb / h
        k1 = arb(fmpq(1, n)) - Hgb
        k2 = arb(fmpq(1, n)) - H * l
        psi = self.Spi / S[n - 2]
        return dict(c=c, b2=b2, h=h, H=H, g=g, l=l, L=L, k1=k1, k2=k2, psi=psi)

    def cells(self):
        """enclosures on [i/M, (i+1)/M]: for f in FN and T(nu) the bound of |df/dc|, |df/dh|; lower bound of psi'' and l'' (in h), of dh/dc"""
        n, M = self.n, self.M
        w = arb(fmpq(1, M))
        self.cell = {}
        for i in range(self.i0, self.i1):
            p, q = self.pt[i], self.pt[i + 1]
            c = hull(p['c'], q['c'])
            b2 = hull(p['b2'], q['b2'])
            if i < 0 <= i + 1 or i <= 0 < i + 1:
                b2 = b2.union(arb(1))
            h, H = hull(p['h'], q['h']), hull(p['H'], q['H'])            # both increasing in c
            l, psi = hull(p['l'], q['l']), hull(p['psi'], q['psi'])      # monotone (Lemma 6 of the paper)
            # g, first crude (h - c) then by the mean value theorem from the two ends
            g = h - c
            gc = (n - 1) * h * g / b2 - 1
            g = (p['g'] + q['g']) / 2 + UNIT * (gc.abs_upper() * w / 2)
            gc = (n - 1) * h * g / b2 - 1
            g = (p['g'] + q['g']) / 2 + UNIT * (gc.abs_upper() * w / 2)
            hc = (n - 1) * h * g / b2
            Hc = n * H * (H - c) / b2
            k2 = arb(fmpq(1, n)) - H * l
            lc = -(n - 1) * h * k2 / (H * b2)
            k2c = -Hc * l - H * lc
            k2 = (p['k2'] + q['k2']) / 2 + UNIT * (k2c.abs_upper() * w / 2)
            lc = -(n - 1) * h * k2 / (H * b2)
            k2c = -Hc * l - H * lc
            x = H * g / b2
            L = x / h
            Lc = L * ((n * H + c) / b2 - 1 / g)
            k1c = -x * ((n * (H - c) + (n - 1) * h + 2 * c) / b2 - 1 / g)
            psi2 = psi * b2 / ((n - 1) * h * g ** 3)
            num = (H - c) * g - k2 * b2
            # sharpen num by the mean value theorem: num = 0-th order from the ends
            pn = (p['H'] - p['c']) * p['g'] - p['k2'] * p['b2']
            qn = (q['H'] - q['c']) * q['g'] - q['k2'] * q['b2']
            nc = (Hc - 1) * g + (H - c) * gc - k2c * b2 + 2 * c * k2
            num = (pn + qn) / 2 + UNIT * (nc.abs_upper() * w / 2)
            l2 = num / ((n - 1) * h * H * g ** 3)
            self.cell[i] = dict(hc=hc, l=lc, H=Hc, L=Lc, k1=k1c, k2=k2c, psi2lo=psi2.lower(), l2lo=max(l2.lower(), arb(0)))


def psi2_tail(E):
    """lower bound of psi'' (in h) for c >= ct: psi >= psi(ct), h < 1, g <= 1-c, so psi b^2/((n-1) h g^3) >= psi(ct)(1+ct)/((n-1)(1-ct)^2)"""
    p = E.pt[E.i1]
    return p['psi'] * (1 + p['c']) / ((E.n - 1) * (1 - p['c']) ** 2)


class Reference:
    """all constants b_f for a reference c_0 = i_ref/M and the interval I = [i_left/M, 1)"""

    def __init__(self, E, iref, ileft, numax, win=16):
        n = E.n
        self.E, self.iref, self.ileft = E, iref, ileft
        p0 = E.pt[iref]
        self.p0 = p0
        h0, l0, psi0 = p0['h'], p0['l'], p0['psi']
        dpsi0 = psi0 / p0['g']
        dl0 = -p0['k2'] / (p0['H'] * p0['g'])
        self.C = C = dpsi0 / (l0 - h0 * dl0)
        self.dl0 = dl0
        # k: psi'' >= 2k on I
        k2 = psi2_tail(E).lower()
        for i in range(ileft, E.i1):
            k2 = min(k2, E.cell[i]['psi2lo'])
        self.k = k = k2 / 2
        assert k > 0
        self.cond = bool(dpsi0 + 2 * k * h0 > C * (n + 1) / (2 * n * n * h0))
        f0 = dict(l=l0, L=p0['L'], k1=p0['k1'], T0=p0['H'], T1=p0['H'] - numax * p0['L'], K0=p0['k2'], K1=p0['k2'] - numax * p0['k1'])
        names = list(f0)

        def vals(p):
            return dict(l=p['l'], L=p['L'], k1=p['k1'], T0=p['H'], T1=p['H'] - numax * p['L'], K0=p['k2'], K1=p['k2'] - numax * p['k1'])

        def ders(c):
            return dict(l=c['l'], L=c['L'], k1=c['k1'], T0=c['H'], T1=c['H'] - numax * c['L'], K0=c['k2'], K1=c['k2'] - numax * c['k1'])

        def P(p):
            return p['psi'] - psi0 + C * (h0 * (p['l'] - l0) - l0 * (p['h'] - h0))
        best = {f: arb(0) for f in names}
        # window |c - c0| <= win/M: |f - f0| <= sup|df/dh| |h - h0|, P >= (1/2) inf P'' (h - h0)^2
        lo, hi = max(ileft, iref - win), min(E.i1, iref + win)
        p2 = None
        sup = {f: arb(0) for f in names}
        for i in range(lo, hi):
            c = E.cell[i]
            v = c['psi2lo'] + C * h0 * c['l2lo']
            v = v.lower()
            p2 = v if p2 is None else min(p2, v)
            for f, d in ders(c).items():
                sup[f] = max(sup[f], (d / c['hc']).abs_upper())
        for f in names:
            best[f] = sup[f] ** 2 / (p2 / 2)
        w = arb(fmpq(1, 2 * E.M))
        # outside: P at the nearer end (P is convex in h, h increases with c, P(c0) = P'(c0) = 0)
        fv = {}
        prev = None
        for i in list(range(ileft, lo)) + list(range(hi, E.i1)):
            a, b = E.pt[i], E.pt[i + 1]
            near = b if i < iref else a
            Pn = P(near).lower()
            assert Pn > 0
            va, vb, d = vals(a), vals(b), ders(E.cell[i])
            for f in names:
                m = max((va[f] - f0[f]).abs_upper(), (vb[f] - f0[f]).abs_upper()) + w * d[f].abs_upper()
                r = (m * m / Pn).upper()
                if r > best[f]:
                    best[f] = r
        # tail c >= ct: P >= P(ct); 1/n <= l <= l(ct), H(ct) <= H < 1, 0 < L < 1/(n h(ct)), 0 < k1 < 1/n, 0 < k2 <= (1 - H(ct))/n
        pt = E.pt[E.i1]
        Pt = P(pt).lower()
        assert Pt > 0
        on = arb(fmpq(1, n))
        rl, rH = hull(on, pt['l']), hull(pt['H'], arb(1))
        rL, rk1, rk2 = hull(arb(0), on / pt['h']), hull(arb(0), on), hull(arb(0), (1 - pt['H']) * on)
        rng = dict(l=rl, L=rL, k1=rk1, T0=rH, T1=rH - numax * rL, K0=rk2, K1=rk2 - numax * rk1)
        for f in names:
            m = (rng[f] - f0[f]).abs_upper()
            r = (m * m / Pt).upper()
            if r > best[f]:
                best[f] = r
        b = {f: best[f].sqrt().upper() for f in names}
        self.b = dict(l=b['l'], L=b['L'], k1=b['k1'], T=max(b['T0'], b['T1']), K=max(b['K0'], b['K1']))
        self.b_all = b

    def delta(self, Psi, sball):
        n = self.E.n
        h0, l0, psi0 = self.p0['h'], self.p0['l'], self.p0['psi']
        return Psi - n * psi0 + self.C * (h0 * h0 / (1 - sball) - n * h0 * l0)

    def bounds(self, Dl, sball, chis):
        """R(chi) (upper bounds on each interval [chi_lo, chi_hi] of chis) and the right side of (14), given an upper bound Dl of Delta"""
        n = self.E.n
        p0 = self.p0
        h0, l0, L0, k10 = p0['h'], p0['l'], p0['L'], p0['k1']
        D = max(Dl.upper(), arb(0))
        eta = (D / (self.k - self.C * self.dl0)).sqrt() / h0
        assert self.cond and eta < 1, "hypotheses of the concentration lemma"
        eps = (D / (1 - eta)).sqrt()
        e = {f: (self.b[f] * eps).upper() for f in self.b}
        kk = k10 - e['k1']
        assert kk > 0
        lam = 1 - sball
        disp = lam * ((1 + D / (2 * self.C * h0)) ** 2 - 1) + (((D / self.C).sqrt() + arb(n).sqrt() * e['l']) / (n * l0)) ** 2
        out = []
        r2 = arb(2).sqrt()
        for (a, b, sa, sb) in chis:                 # exact ends a < b as balls, squares sa, sb
            beta = kk * (2 - arb(fmpq(n - 2, n)) * sb) + (n - 2) * L0 * l0 * sa - (arb(2 * (n - 2))).sqrt() * b * L0 * e['l']
            assert beta > 0
            sig = (beta + e['L'] ** 2 / 2).sqrt() - e['L'] / r2
            assert sig > 0
            out.append((e['T'] / sig + arb(n - 2).sqrt() * b * e['K'] / (n * sig * sig)).upper())
        return out, disp.upper(), eta
