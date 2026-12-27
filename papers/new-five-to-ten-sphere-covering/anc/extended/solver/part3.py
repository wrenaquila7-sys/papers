"""Part 3 with the remainder on S_1 kept: the inequality

  alpha_E(p) (1-chi^2) + alpha_L(p) chi^2 - R C3(q; chi) - R^2 C4(chi) > 0                                                   (*)

for every s_M in the range allowed by Part 2, every chi, and epsilon <= R = R_+(chi), where for a pair (p, q) with
e^x - 1 - x >= p x^2 + q x^3 on R (minor.py)
  alpha_A(p) = (p E_1|P_A B|^2 - E_0|P_A B|^2/2)/d_A,
  C3(q; chi) = sum_k binom(3,k) theta_k(q) sqrt(1-chi^2)^(3-k) chi^k,  theta_k(q)^2 = D^T G_k D,  D_pat = 6 q E_1 xi^pat - E_0 xi^pat,
  C4(chi)    = an upper bound of Lambda(W^4)/eps^4 over all Y with |y| = eps and the given chi, where
  Lambda(W^4) = omega_0 E_0 W^4 + F_lo^-1 sum_{k>=1} omega_k int_{S_0} W^4 exp(-(m_k |xi|^2 + a_k S^2)/2) dxi  >=  E_0 R(W),
  m_k = (1-t_k) mu_hi, a_k = (1-t_k)(1-mu_hi) + t_k lam', mu_hi = n s_hi/(n-1), lam' = 1 - min(s_+, s_hi + delta_+)
(s_hi the upper end of the group of s_M cells).  (*) implies D e^W > 0, that is Psi_G > Psi_*(s_M).
C4 is bounded type by type: Lambda(W^4) = 2^-4 sum_tau N_tau K_tau hom_tau(Y), each hom_tau in its range (ranges())."""
from fractions import Fraction as F
import math
import os
from iv import I, cv, PI
from jets import Jet, close_tm
from moments import qn_jets, base_values, two_pi_pow
from pattern import load_or_make
from mom import Rec
import graph4
from graph4 import ALL, COUNT, DEG, DEGS, KAPPA, PATS8
from graph3 import ALL3, COUNT3, KAPPA3
ZERO = I(0, 0)
IDX = {nm: i for i, nm in enumerate(ALL)}


def hat_weights(nodes):
    """omega_k = int_0^1 (1-t)^3/6 hat_k(t) dt, exact"""
    def prim(c0, c1, lo, hi):
        # int_lo^hi (1-t)^3/6 (c0 + c1 t) dt with u = 1-t: (c0 + c1 - c1 u) u^3/6
        a, b = 1 - F(hi), 1 - F(lo)
        return ((c0 + c1) * (b ** 4 - a ** 4) / 4 - c1 * (b ** 5 - a ** 5) / 5) / 6
    om = [F(0)] * len(nodes)
    for k in range(len(nodes) - 1):
        a, b = F(nodes[k]), F(nodes[k + 1])
        om[k + 1] += prim(-a / (b - a), 1 / (b - a), a, b)
        om[k] += prim(b / (b - a), -1 / (b - a), a, b)
    assert sum(om) == F(1, 24) and all(x > 0 for x in om)
    return om


NODES = [F(k, 32) for k in range(16)] + [F(k, 16) for k in range(8, 17)]
OMEGA = hat_weights(NODES)


def half_power(x, k2):
    """x^(k2/2), x an interval > 0, k2 an integer"""
    r = cv(1)
    for _ in range(abs(k2) // 2):
        r = r * x
    if abs(k2) % 2:
        r = r * x.sqrt()
    return 1 / r if k2 < 0 else r


def ranges(n, x0, x1):
    """[lo, hi] of the 15 homomorphism sums over all symmetric Y with zero diagonal, sum_{i<j} Y_ij^2 = 1, entry sum 0 and
    chi in [x0, x1]; rho^2 = |Y 1|^2 = (n-2) chi^2.  See the graph bounds in the paper."""
    x0, x1 = F(x0), F(x1)
    N = F(n * (n - 1), 2)
    a2, b2 = cv((n - 2) * x0 * x0), cv((n - 2) * x1 * x1)         # rho^2 at the two ends
    a4, b4 = a2.sqr(), b2.sqr()
    b1 = b2.sqrt()
    q1, q0 = 1 - F(n - 2, n) * x0 * x0, 1 - F(n - 2, n) * x1 * x1     # q = 1 - rho^2/n decreases with chi: q <= q1, q >= q0
    kap = (cv(F(2 * (n - 2), n - 1) * q1)).sqrt()                     # >= |K|_op
    f4 = F(n * n - 3 * n + 3, n * (n - 1))
    m = n - 1
    fK = F(m * m - 3 * m + 3, m * (m - 1))                            # sum lam^4 <= fK (sum lam^2)^2 for trace zero in dimension n-1
    s211 = (cv(2 - F(4, n))).sqrt() * kap * b1
    fk = b2 * b1 * kap * (n - 2) / cv(n * (n - 1)).sqrt()
    r = {}
    r['K2^4'] = (cv(F(2) / N), cv(2))
    r['P3(3,1)'] = (-(cv(2).sqrt() * b1), cv(2).sqrt() * b1)
    r['P3(2,2)'] = (cv(F(4, n)), cv(2))
    r['K3(2,1,1)'] = (cv(-F(n - 2, n - 1)), cv(F(n - 2, n - 1)))
    r['P4(2,1,1)'] = (a2 * F(2, n) - s211, b2 * F(2, n) + s211)
    r['P4(1,2,1)'] = (-b2, b2 * F(n - 2, n))
    r['K13(2,1,1)'] = (a4 / (n * (n - 1)), b2)
    r['C4'] = (cv(4 * q0 * q0 / (n - 1)) + a4 * F(2, n * n), cv(4 * q1 * q1 * fK) + kap.sqr() * b2 * F(4, n) + b4 * F(2, n * n))
    r['paw'] = (-(cv(F(n - 2, n - 1)).sqrt() * b1), cv(F(n - 2, n - 1)).sqrt() * b1)
    r['P5'] = (a4 / n, kap.sqr() * b2 + b4 / n)
    r['K14'] = (a4 / n, b4 * f4)
    r['fork'] = (a4 / n - fk, b4 / n + fk)
    r['2K2^2'] = (cv(4), cv(4))
    r['K2^2+P3'] = (a2 * 2, b2 * 2)
    r['2P3'] = (a4, b4)
    out = {}
    for nm in ALL:
        lo, hi = r[nm]
        out[nm] = I(lo.lo, hi.hi)
    return out


class Expansion:
    def __init__(self, n, fam, patdir, K, pairs, log=print):
        self.n, self.fam, self.K, self.pairs = n, fam, K, pairs
        self.pd = load_or_make(n, patdir)
        assert self.pd['cub'] == self.pd['cub_alt']
        self.dE, self.dL = n * (n - 3) // 2, n - 1
        self.pats4 = sorted(set(self.pd['quad']['E']) | set(self.pd['quad']['L']), reverse=True)
        self.pats6 = self.pd['pats6']

    # ---- moments on a cell of s_M ----
    def jets(self, a_lo, a_hi):
        n, K = self.n, self.K
        qn, aj = qn_jets(self.fam, n, a_lo, a_hi, K)
        base = base_values(n, qn, aj)
        R = Rec(n, 1 - aj, base)
        one = Jet.const(1, K)
        F0, F1 = base[n]
        inv0, inv1 = one / F0, one / F1
        out = {'F0': F0}
        E0 = {p: R.m0(p) * inv0 for p in set(self.pats4) | set(self.pats6) | set(PATS8)}
        E1 = {p: R.m1(p) * inv1 for p in set(self.pats4) | set(self.pats6)}

        def lin(form, E):
            acc = None
            for p, c in form.items():
                if c:
                    t = E[p] * c
                    acc = t if acc is None else acc + t
            return acc
        for A, d in (('E', self.dE), ('L', self.dL)):
            out['e1' + A] = lin(self.pd['quad'][A], E1) / d
            out['e0' + A] = lin(self.pd['quad'][A], E0) / d
        X, Y = [E1[p] * 6 for p in self.pats6], [E0[p] for p in self.pats6]
        m = len(self.pats6)
        for k in range(4):
            G = self.pd['cub'][k]
            GX = [lin({j: G[i][j] for j in range(m)}, X) for i in range(m)]
            GY = [lin({j: G[i][j] for j in range(m)}, Y) for i in range(m)]
            xx = xy = yy = None
            for i in range(m):
                if GX[i] is not None:
                    t = X[i] * GX[i]
                    xx = t if xx is None else xx + t
                    t = Y[i] * GX[i]
                    xy = t if xy is None else xy + t
                    t = Y[i] * GY[i]
                    yy = t if yy is None else yy + t
            out['xx%d' % k], out['xy%d' % k], out['yy%d' % k] = xx, xy, yy
        for d in DEGS:
            out[('kap', d)] = lin(KAPPA[d], E0)
        for nm in ALL3:
            out[('k31', nm)] = lin(KAPPA3[nm], E1)
            out[('k30', nm)] = lin(KAPPA3[nm], E0)
        for A in 'EL':
            if self.pd['quart'][A]:
                out[('q4', A)] = lin(self.pd['quart'][A], E0)       # E_0|P_A B|^4, for the paper's tensor bound
        return out

    def cell(self, s0, s1):
        n = self.n
        a0, a1 = 1 - F(n, n - 1) * s1, 1 - F(n, n - 1) * s0
        am = (a0 + a1) / 2
        jm, jc = self.jets(am, am), self.jets(a0, a1)
        c = Cell(self, jm, jc, (a1 - a0) / 2)
        c.s0, c.s1 = s0, s1
        return c

    # ---- numerators: moments of the raised weights ----
    def numer(self, m2, a2):
        """{pattern: int_{S_0} xi^pattern exp(-(m2 |xi|^2 + a2 S^2)/2)} for the degree-8 patterns, m2 >= 0"""
        n = self.n
        if m2 == 0:
            # int_{S_0} xi^p f(S) dxi = prod p_i!/(n+7)! int_0^oo z^{n+7} f(z) dz
            if (n + 8) % 2 == 0:
                g = cv(math.factorial((n + 8) // 2 - 1))
            else:
                h = (n + 7) // 2
                g = PI.sqrt() * F(math.factorial(2 * h), 4 ** h * math.factorial(h))
            # int_0^oo z^{n+7} e^{-a z^2/2} dz = 2^{(n+6)/2} Gamma((n+8)/2) a^{-(n+8)/2}
            z = half_power(cv(2), n + 6) * g / math.factorial(n + 7) * half_power(cv(F(a2)), -(n + 8))
            return {p: z * math.prod(math.factorial(x) for x in p) for p in PATS8}
        d = F(m2) + F(a2)
        ap = F(a2) / d
        base = self.base_point(ap)
        R = Rec(n, 1 - cv(ap), base)
        sc = half_power(cv(d), -(n + 8))
        return {p: R.m0(p) * sc for p in PATS8}

    def base_point(self, a):
        """{m: (M_0(0), None)} for m = n, n-2, ... at the point a"""
        n = self.n
        mu = 1 - cv(a)
        q = self.fam.Q_only(a, range(n % 2, n + 1, 2))
        out = {}
        for m in range(n % 2, n + 1, 2):
            if m == 0:
                out[0] = (cv(1), None)
                continue
            det = cv(1)
            for _ in range(m - 1):
                det = det * mu
            det = det * (cv(a) * (m - 1) + 1)
            out[m] = (two_pi_pow(m) / det.sqrt() * q[m], None)
        return out

    def group_numer(self, s_hi, lam):
        """kappa transforms of V_p = sum_{k>=1} omega_k int xi^p w_k for the weights of a group of cells with upper end s_hi"""
        n = self.n
        mu = F(n, n - 1) * s_hi
        assert 0 < lam < 1 and mu > 0
        V = {p: ZERO for p in PATS8}
        for t, w in zip(NODES[1:], OMEGA[1:]):
            m2, a2 = (1 - t) * mu, (1 - t) * (1 - mu) + t * lam
            v = self.numer(m2, a2)
            for p in PATS8:
                assert v[p].gt0()
                V[p] = V[p] + v[p] * w
        return {d: lin_iv(KAPPA[d], V) for d in DEGS}


def quartic_tensor(X, cell, V, cb, y):
    """the paper's bound (f_E^{1/4} chibar + f_L^{1/4} chi)^4 with f_A = (omega_0 E_0|P_A B|^4 + V_A/F_lo)/d_A; V the pattern moments of the raised weights"""
    f = []
    for A, d in (('E', X.dE), ('L', X.dL)):
        f.append(((cell.close(('q4', A)) * OMEGA[0] + lin_iv(X.pd['quart'][A], V) / cell.F0) / d).upper().sqrt().upper().sqrt().upper())
    return ((f[0] * cb + f[1] * y) ** 4).upper()


def lin_iv(form, V):
    acc = ZERO
    for p, c in form.items():
        acc = acc + V[p] * c
    return acc


class Cell:
    """closed enclosures on a cell of s_M; combinations with (p, q) are formed on the jets and then closed"""

    def __init__(self, X, jm, jc, half):
        self.X, self.jm, self.jc, self.half = X, jm, jc, half
        self.F0 = self.close('F0').lower()
        assert self.F0.gt0()
        self.kap0 = {d: self.close(('kap', d)) for d in DEGS}
        self._al, self._th, self._cu = {}, {}, {}
        # floats at the midpoint, for the choice of the pair
        g = lambda k: jm[k].c[0].mid_float()
        self.f = {k: g(k) for k in ['e1E', 'e1L', 'e0E', 'e0L'] + [a + str(k) for a in ('xx', 'xy', 'yy') for k in range(4)]}
        self.f3 = [(g(('k31', nm)) * COUNT3[nm] / 8, g(('k30', nm)) * COUNT3[nm] / 48) for nm in ALL3]

    def close(self, key):
        return close_tm(self.jm[key], self.jc[key], self.half)

    def alpha(self, i):
        """(alpha_E(p_i), alpha_L(p_i)) lower bounds"""
        r = self._al.get(i)
        if r is None:
            p = self.X.pairs[i][0]
            r = self._al[i] = tuple(close_tm(self.jm['e1' + A] * p - self.jm['e0' + A] / 2, self.jc['e1' + A] * p - self.jc['e0' + A] / 2, self.half).lower() for A in 'EL')
        return r

    def cubic(self, i):
        """coefficients c_tau with q E_1 W^3 - E_0 W^3/6 = sum c_tau hom_tau(Y), in the order of ALL3"""
        r = self._cu.get(i)
        if r is None:
            q = self.X.pairs[i][1]
            r = self._cu[i] = [close_tm(*(j['k31', nm] * q - j['k30', nm] / 6 for j in (self.jm, self.jc)), self.half) * F(COUNT3[nm], 8) for nm in ALL3]
        return r

    def theta(self, i):
        """theta_k(q_i), k = 0..3, upper bounds"""
        r = self._th.get(i)
        if r is None:
            q = self.X.pairs[i][1]
            r = []
            for k in range(4):
                t = [j['xx%d' % k] * (q * q) - j['xy%d' % k] * (2 * q) + j['yy%d' % k] for j in (self.jm, self.jc)]
                u = close_tm(t[0], t[1], self.half).upper()
                assert u.hi >= 0
                r.append(u.sqrt().upper())
            self._th[i] = r
        return r


class ChiGrid:
    """chi intervals [j/NCHI, (j+1)/NCHI] with the ranges of the 15 types and powers used in C3"""

    def __init__(self, n, nchi):
        self.n, self.nchi = n, nchi
        self.x = [F(j, nchi) for j in range(nchi + 1)]
        self.rg = [ranges(n, self.x[j], self.x[j + 1]) for j in range(nchi)]
        self.cb = [(1 - cv(self.x[j]) * cv(self.x[j])).sqrt().upper() for j in range(nchi)]
        self.w3 = []
        for j in range(nchi):
            c, y = self.cb[j], cv(self.x[j + 1]).upper()
            self.w3.append(((c * c * c).upper(), (c * c * y * 3).upper(), (c * y * y * 3).upper(), (y * y * y).upper()))
        self.x2 = [cv(x * x) for x in self.x]


def quartic_K(cell, kn):
    """K_tau = N_tau (omega_0 kappa_tau(E_0) + kappa_tau(V)/F_lo)/16 as intervals"""
    out = {}
    for d in DEGS:
        out[d] = cell.kap0[d] * OMEGA[0] + kn[d] / cell.F0
    return {nm: out[DEG[nm]] * F(COUNT[nm], 16) for nm in ALL}


def quartic_types(Kt, rg):
    """type-by-type upper bound of sum K_tau hom_tau"""
    acc = ZERO
    for nm in ALL:
        acc = acc + (Kt[nm] * rg[nm]).upper()
    return acc.upper()


def lead_lb(aE, aL, x2a, x2b):
    u = aE * (1 - x2a) + aL * x2a
    v = aE * (1 - x2b) + aL * x2b
    return u.mini(v).lower()
