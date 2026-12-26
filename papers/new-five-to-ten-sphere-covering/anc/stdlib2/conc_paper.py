# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""Part 2: the concentration step (Lemma 9, the bounds e_f after it, Proposition 10) on bands of s, rigorously.

For a band [s-, s+] and each cell of s in it, a reference c0 = j/M (a mesh node) is chosen by a float heuristic; then
with I = [floor((1-2 s+) M)/M, 1) the program checks (all in interval arithmetic):
  k = inf_I psi''/2 > 0 (mesh enclosures on [c_min, 9/10], the bound of Lemma 7 on [9/10, 1)),
  ell0' < 0, C = psi0'/(ell0 - h0 ell0') > 0, kappa_{1,0} > 0, L0 > 0, psi0' + 2 k h0 > C (n+1)/(2 n^2 h0),
  constants b_f with |f - f0| <= b_f sqrt(P) on I for f in {ell, L, kappa1, T_nu, K_nu} (nu = 0 and nu = n s+/(n-1)),
  Delta <= Delta_+ on the cell (value at the midpoint plus |dDelta/ds| times half the width), eta < 1,
  kappa_{1,0} > e_kappa, and for 40 intervals of chi: beta > 0, sigma > 0, and the bound R(chi) of (13);
  and the bound (14) for s - s_M.
"""
from fractions import Fraction as F
import math
import time
from iv import I, cv, frac, PI, hullall
from exitfun import ExitFunctions
NCHI = 40
W = 14
C_T = F(9, 10)

class Mesh:

    def __init__(self, n, M, cmin, log=print):
        t0 = time.time()
        self.n, self.M = (n, M)
        X = ExitFunctions(n)
        self.X = X
        self.imin = math.floor(cmin * M) - 1
        self.imax = 9 * M // 10
        self.node = {}
        for i in range(self.imin, self.imax + 1):
            self.node[i] = X.point(F(i, M))
        self.box = {}
        for i in range(self.imin, self.imax):
            pm = X.point(F(2 * i + 1, 2 * M))
            self.box[i] = X.box(self.node[i], self.node[i + 1], pm, F(i, M), F(i + 1, M))
        log('   mesh n=%d M=%d nodes %d..%d built in %.1f s' % (n, M, self.imin, self.imax, time.time() - t0))
        n_ = n
        ct = cv(C_T)
        t = self.node[self.imax]
        assert F(self.imax, M) == C_T
        self.tail = dict(psi=t['psi'], psi2_lb=(t['psi'] * (1 + ct) / ((1 - ct) * (1 - ct) * (n_ - 1))).lower(), ell=I(cv(F(1, n_)).lo, cv(1 / (n_ * C_T)).hi), H=I(ct.lo, cv(1).hi), L=I(cv(C_T ** 2 / (n_ + C_T ** 2)).lo, cv(1 / (n_ * C_T)).hi), k1=I(0, cv((n_ - (n_ - 2) * C_T ** 2) / (n_ * (n_ + C_T ** 2))).hi), k2=I(0, cv((1 - C_T) / n_).hi))

def reference(mesh, j, sp):
    """reference c0 = j/M for a band with right end sp; returns the data used on the cells"""
    n, M = (mesh.n, mesh.M)
    r = mesh.node[j]
    c0, h0, l0, L0, k10, H0, lp0, pp0, psi0, k20 = (r[x] for x in ('c', 'h', 'ell', 'L', 'k1', 'H', 'ellp', 'psip', 'psi', 'k2'))
    C = pp0 / (l0 - h0 * lp0)
    nu = F(n, n - 1) * sp
    im = math.floor((1 - 2 * sp) * M)
    assert mesh.imin <= im and im <= j - W and (j + W <= mesh.imax), (im, j)
    tl = mesh.tail
    inf_psi2 = tl['psi2_lb']
    for i in range(im, mesh.imax):
        inf_psi2 = inf_psi2.mini(mesh.box[i]['psi2'].lower())
    kk = inf_psi2.lower().divint(2)
    ok = kk.gt0() and lp0.lt0() and C.gt0() and k10.gt0() and L0.gt0()
    ok = ok and (pp0 + kk * h0 * 2).lo > (C * F(n + 1, 2 * n * n) / h0).hi
    if not ok:
        raise AssertionError('reference conditions fail at j=%d band %s' % (j, sp))

    def vec(v):
        H, L, k1, k2, ell = (v['H'], v['L'], v['k1'], v['k2'], v['ell'])
        return (ell - l0, L - L0, k1 - k10, H - H0, H - L * nu - (H0 - L0 * nu), k2 - k20, k2 - k1 * nu - (k20 - k10 * nu))

    def dvec(v):
        return (v['ellp'], v['Lp'], v['k1p'], v['Hp'], v['Hp'] - v['Lp'] * nu, v['k2p'], v['k2p'] - v['k1p'] * nu)
    out = [I(0, 0)] * 7
    Pt = tl['psi'] - psi0 + C * (h0 / n - l0)
    assert Pt.gt0(), 'tail P not positive'
    sPt = Pt.lower().sqrt().lower()
    tv = dict(H=tl['H'], L=tl['L'], k1=tl['k1'], k2=tl['k2'], ell=tl['ell'])
    for idx, x in enumerate(vec(tv)):
        out[idx] = out[idx].maxi((x.mag() / sPt).upper())
    p2 = None
    l2 = None
    for i in range(j - W, j + W):
        b = mesh.box[i]
        p2 = b['psi2'].lower() if p2 is None else p2.mini(b['psi2'].lower())
        l2 = b['ell2p_formula'].lower() if l2 is None else l2.mini(b['ell2p_formula'].lower())
    if l2.lo < 0:
        l2 = I(0, 0)
    scale = (p2 + C.lower() * h0.lower() * l2).lower().divint(2).sqrt().lower()
    assert scale.gt0()
    for i in range(im, mesh.imax):
        b = mesh.box[i]
        if j - W <= i < j + W:
            for idx, x in enumerate(dvec(b)):
                out[idx] = out[idx].maxi((x.mag() / scale).upper())
        else:
            z = mesh.node[i + 1] if i < j - W else mesh.node[i]
            Pz = z['psi'] - psi0 + C * (h0 * (z['ell'] - l0) - l0 * (z['h'] - h0))
            assert Pz.gt0(), ('P not positive', i, j)
            rt = Pz.lower().sqrt().lower()
            for idx, x in enumerate(vec(b)):
                out[idx] = out[idx].maxi((x.mag() / rt).upper())
    b_ell, b_L, b_k1 = (out[0], out[1], out[2])
    b_T = out[3].maxi(out[4])
    b_K = out[5].maxi(out[6])
    return dict(C=C, h0=h0, l0=l0, L0=L0, k10=k10, lp0=lp0, psi0=psi0, kk=kk, b=(b_ell, b_L, b_k1, b_T, b_K), j=j)

class Regular:
    """Psi_*(s), d Psi_*/ds on cells, from the orthant family"""

    def __init__(self, n, fam):
        self.n, self.fam = (n, fam)

    def a(self, s):
        return 1 - F(self.n, self.n - 1) * F(s)

    def psi(self, s):
        Q, N = self.fam.QN(self.n, self.a(s))
        return N / Q

    def dpsi_cell(self, s0, s1):
        n = self.n
        a0, a1 = (self.a(s0), self.a(s1))
        Qa, Na = self.fam.QN(n, a0)
        Qb, Nb = self.fam.QN(n, a1)
        Q2a, N2a = self.fam.QN(n - 2, a0)
        Q2b, N2b = self.fam.QN(n - 2, a1)
        Q, N, Q2, N2 = (Qa.hull(Qb), Na.hull(Nb), Q2a.hull(Q2b), N2a.hull(N2b))
        psi = (Na / Qa).hull(Nb / Qb)
        a = I(cv(a1).lo, cv(a0).hi)
        dth = cv(F(n, n - 1)) / ((1 + a * (n - 2)) * ((1 + a * (n - 1)) * (1 + a * (n - 3))).sqrt())
        return cv(F(n * (n - 1), 4)) / PI * (N2 - psi * Q2) / Q * dth

def concentration(n, mesh, reg, s_lo, s_hi, bandw, ncell, log=print):
    M = mesh.M
    step = M // 200 if M == 1000 else M // 400
    guess = {}
    for j in range(-M // 4, 4 * M // 5, step):
        if j >= mesh.imin + 20:
            v = mesh.node[j]
            guess[j] = 1 - (v['h'] / (v['ell'] * n)).mid_float()
    bands = []
    s = F(s_lo)
    worst_eta = 0.0
    while s < s_hi:
        e = min(s + bandw, s_hi)
        Rp = [I(0, 0)] * NCHI
        disp = I(0, 0)
        dmax = 0.0
        cache = {}
        Ncell = math.ceil((e - s) * ncell)
        for ic in range(Ncell):
            a, b = (s + (e - s) * ic / Ncell, s + (e - s) * (ic + 1) / Ncell)
            m = (a + b) / 2
            j = min(guess, key=lambda k: abs(guess[k] - float(m)))
            if j not in cache:
                cache[j] = reference(mesh, j, e)
            r = cache[j]
            C, h0, l0, L0, k10 = (r['C'], r['h0'], r['l0'], r['L0'], r['k10'])
            slope = reg.dpsi_cell(a, b) + C * h0 * h0 / (1 - I(cv(a).lo, cv(b).hi)).sqr()
            Delta_m = reg.psi(m) - r['psi0'] * n + C * (h0 * h0 / (1 - cv(m)) - h0 * l0 * n)
            Delta = (Delta_m + slope.mag() * F(b - a, 2)).upper()
            if not Delta.gt0():
                raise AssertionError('Delta upper bound not positive (impossible for a correct computation)')
            eta = (Delta / (r['kk'] - C * r['lp0'])).sqrt() / h0
            if not eta.hi < cv(1).lo:
                raise AssertionError('eta >= 1 at s=%s' % m)
            worst_eta = max(worst_eta, eta.fhi())
            fac = (Delta / (1 - eta)).sqrt()
            e_ell, e_L, e_k1, e_T, e_K = (x * fac for x in r['b'])
            if not k10.lo > e_k1.hi:
                raise AssertionError('kappa_{1,0} <= e_kappa at s=%s' % m)
            lam = 1 - cv(a)
            dsp = lam * ((1 + Delta / (C * h0 * 2)).sqr() - 1) + (((Delta / C).sqrt() + cv(n).sqrt() * e_ell) / (l0 * n)).sqr()
            disp = disp.maxi(dsp.upper())
            for t in range(NCHI):
                x = I(cv(F(t, NCHI)).lo, cv(F(t + 1, NCHI)).hi)
                x2 = x.sqr()
                beta = (k10 - e_k1) * (2 - x2 * F(n - 2, n)) + L0 * l0 * x2 * (n - 2) - cv(2 * (n - 2)).sqrt() * x * L0 * e_ell
                if not beta.gt0():
                    raise AssertionError('beta <= 0 at s=%s chi=%d/40' % (m, t))
                sg = (beta + e_L.sqr().divint(2)).sqrt() - e_L / cv(2).sqrt()
                if not sg.gt0():
                    raise AssertionError('sigma <= 0')
                R = e_T / sg + cv(n - 2).sqrt() * x * e_K / (sg.sqr() * n)
                Rp[t] = Rp[t].maxi(R.upper())
            dmax = max(dmax, Delta.fhi())
        bands.append(dict(s0=s, s1=e, R=[x.hi for x in Rp], Rint=Rp, disp=disp, refs=sorted(cache)))
        log('   s in [%.4f, %.4f]: Delta <= %.4f, R <= %.4f (chi=0), %.4f (chi=1/2), %.4f (chi=1), s - s_M <= %.4f, refs %s' % (float(s), float(e), dmax, Rp[0].fhi(), Rp[NCHI // 2].fhi(), Rp[-1].fhi(), disp.fhi(), ','.join(('%g' % (k / M) for k in sorted(cache)))))
        s = e
    return (bands, worst_eta)
