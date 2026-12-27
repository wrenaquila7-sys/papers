"""Quartic bound for the extension: node-wise majorants (X2) and graph sums conditioned on h3 = sum d_j^2 and h1 = sum Y_ij^4 (X3).

Normalisation |y| = 1, rho^2 = |Y1|^2 = (n-2) chi^2, d_j = sum_i Y_ij^2 (sum 2, each <= 1), D = sum d_j^2, P = sum_ij Y_ij^4, K = Pi Y Pi, g >= max|Y_ij|.
Relations used on a cell D in [D0, D1], P in [P0, P1] (see the finite extension in the paper):
  P <= D,  P <= 2 g^2,  D <= 1 + P/2;                                                 (cells violating them are empty)
  tr Y^4 <= 4 - 2D + P;   |sum Y_ij^2 (Y^2)_ij| <= min(D - P, 1 - P/2);   |sum_j c_j r_j| <= sqrt(P) rho,  c_j = sum_i Y_ij^3;
  |sum d_j (Yr)_j - 2 rho^2/n| <= sqrt(D - 4/n) |Kr|;   |Kr| <= kop rho,  kop^4 <= tr K^4 <= tr Y^4,  kop^2 <= |Y|_op^2 <= 2 - max Y_ij^2 <= 2 - P/2;
  |sum (Y^3)_jj r_j| <= sqrt(2(n-2)/(n-1)) sqrt(D - D^2/2) rho;   sum d_j r_j^2 <= min(1, sqrt D) rho^2;
cubic types:  -2 g_- <= sum Y^3 <= 2 g_+,  |sum Y^3| <= sqrt(2P);  |sum d_j r_j| <= sqrt(D - 4/n) rho;  |sum r_j^3| <= (n-2) rho^3/sqrt(n(n-1));
  |tr Y^3| <= sqrt2 sqrt(4 - 3D + P) and <= 2 q kop + 3 kop rho^2/n;  |r^T Y r| <= kop rho^2;
together with the unconditional ranges of part3.ranges."""
from fractions import Fraction as F
import math
from iv import I, cv
from part3 import ALL, COUNT, DEG, DEGS, KAPPA, PATS8, NODES, OMEGA, ranges, lin_iv, ZERO
from boot import g_edge
DE = [F(0), F(4, 10), F(7, 10), F(9, 10), F(1), F(11, 10), F(5, 4), F(7, 5), F(8, 5), F(9, 5), F(2)]
PE = [F(0), F(3, 20), F(7, 20), F(3, 5), F(9, 10), F(6, 5), F(3, 2), F(7, 4), F(2)]


def _cut(r, lo=None, hi=None):
    a, b = r.lo, r.hi
    if lo is not None:
        a = max(a, lo.lo)
    if hi is not None:
        b = min(b, hi.hi)
    return I(a, b) if a <= b else None


def cond_ranges(n, x0, x1, gp=None, gm=None, cubic=False):
    """list of range lists, one per nonempty (D, P) cell; the union of the cells contains (D, P) of every admissible Y.
    gp, gm: upper bounds of max Y_ij and of max (-Y_ij) (points; default g_edge).  With cubic=True the entries are pairs
    (ranges of the 15 quartic types, ranges of the 5 cubic types)."""
    base = ranges(n, x0, x1)
    g = g_edge(n, x0, x1)
    gp = g if gp is None else g.mini(gp)
    gm = g if gm is None else g.mini(gm)
    g2 = gp.maxi(gm).sqr().upper()
    a2, b2 = cv((n - 2) * F(x0) ** 2), cv((n - 2) * F(x1) ** 2)
    b1, b4 = b2.sqrt(), b2.sqr()
    gam2 = F(2 * (n - 2), n - 1)
    q1 = 1 - F(n - 2, n) * F(x0) ** 2
    kap = cv(gam2 * q1).sqrt()
    out = []
    for D0, D1 in zip(DE, DE[1:]):
        if D1 < F(4, n):
            continue
        for P0, P1 in zip(PE, PE[1:]):
            # empty cells: P <= D, P <= 2 max(gp, gm)^2, D <= 1 + P/2
            if P0 > D1 or cv(P0).lo > (g2 * 2).hi or D0 > 1 + P1 / 2:
                continue
            p1 = cv(P1).mini(g2 * 2).upper()
            r = dict(base)
            c4 = (p1 + 4 - 2 * D0).upper()
            kop = kap.mini(c4.sqrt().sqrt()).mini(cv(2 - P0 / 2).sqrt()).upper()
            k3 = cv(min(max(D1 - P0, F(0)), 1 - P0 / 2))
            dd = 1 if D0 <= 1 <= D1 else (D1 if D1 < 1 else D0)
            pw = cv(gam2 * (dd - F(dd) ** 2 / 2)).sqrt() * b1
            s31 = p1.sqrt() * b1
            sd = cv(max(F(0), D1 - F(4, n))).sqrt()
            s211 = sd * kop * b1
            fk = b2 * b1 * kop * (n - 2) / cv(n * (n - 1)).sqrt()
            new = {'K2^4': (cv(P0), p1), 'P3(3,1)': (-s31, s31), 'P3(2,2)': (cv(D0), cv(D1)), 'K3(2,1,1)': (-k3, k3),
                   'P4(2,1,1)': (a2 * F(2, n) - s211, b2 * F(2, n) + s211), 'C4': (None, c4), 'paw': (-pw, pw),
                   'P5': (None, kop.sqr() * b2 + b4 / n), 'fork': (a2.sqr() / n - fk, b4 / n + fk),
                   'K13(2,1,1)': (None, b2 * (cv(D1).sqrt() if D1 < 1 else cv(1)))}
            ok = True
            for nm, (lo, hi) in new.items():
                z = _cut(r[nm], lo, hi)
                if z is None:
                    ok = False
                    break
                r[nm] = z
            if not ok:
                continue
            q = [r[nm] for nm in ALL]
            if not cubic:
                out.append(q)
                continue
            root = (p1 * 2).sqrt()                                   # |sum Y^3| <= (sum Y^2 sum Y^4)^{1/2}
            up, dn = (gp * 2).mini(root).upper(), (gm * 2).mini(root).upper()
            v21, v13 = (sd * b1).upper(), (b2 * b1 * (n - 2) / cv(n * (n - 1)).sqrt()).upper()
            t3 = (cv(max(F(0), 4 - 3 * D0)) + p1).sqrt() * cv(2).sqrt()
            t3 = t3.mini(kop * (2 * q1) + kop * b2 * F(3, n)).upper()
            v4 = (kop * b2).upper()
            out.append((q, [I(-dn.hi, up.hi), I(-v21.hi, v21.hi), I(-v13.hi, v13.hi), I(-t3.hi, t3.hi), I(-v4.hi, v4.hi)]))
    return out


def joint_bound(Kl, cu, b, cells):
    """max over the cells of b C3 + b^2 C4: Kl the 15 quartic coefficients, cu the 5 cubic ones, b a point >= eps"""
    best = None
    b2 = (b * b).upper()
    for rq, rc in cells:
        q = c = 0
        for k, r in zip(Kl, rq):
            q += (k * r).hi
        for k, r in zip(cu, rc):
            c -= (k * r).lo
        v = b * I(max(c, 0), max(c, 0)) + b2 * I(max(q, 0), max(q, 0))
        if best is None or v.hi > best:
            best = v.hi
    return I(best, best)


def quartic_cond(Kl, crs):
    """max over the cells of the type sums; Kl = list of the 15 coefficients (intervals) in the order of ALL"""
    best = None
    for rl in crs:
        acc = 0
        for k, r in zip(Kl, rl):
            acc += (k * r).hi
        if best is None or acc > best:
            best = acc
    return I(best, best)


class Majorants:
    """numerators with the majorant chosen node by node: (i) U1 = (xi^T G_M xi - lam' S^2)/2, (ii) U2 = eps' (A |xi - S1/n|^2 + tau S^2)/2"""

    def __init__(self, X, nchi):
        self.X, self.n, self.nchi = X, X.n, nchi
        self.c1 = {}

    def case1(self, s_hi, lam):
        """list over the nodes t > 0 of {pattern: moment} for the majorant (i)"""
        key = (s_hi, lam)
        r = self.c1.get(key)
        if r is None:
            mu = F(self.n, self.n - 1) * s_hi
            assert 0 < lam < 1
            r = self.c1[key] = [self.X.numer((1 - t) * mu, (1 - t) * (1 - mu) + t * lam) for t in NODES[1:]]
        return r

    def params2(self, eps, x0, x1, tau):
        """eps' (Fraction >= eps) and A (Fraction >= the bound of Lemma 11 (ii)) for chi in [x0, x1]"""
        n = self.n
        e1 = F(math.ceil(eps.fhi() * 10 ** 8) + 1, 10 ** 8)
        assert eps.hi < cv(e1).lo
        a = (cv(F(2 * (n - 2), n - 1)) * (1 - F(n - 2, n) * F(x0) ** 2)).sqrt()
        a1 = F(math.ceil(a.fhi() * 10 ** 8) + 1, 10 ** 8)
        assert a.hi < cv(a1).lo
        return e1, a1 + F(n - 2, n * n) * F(x1) ** 2 / tau

    def node2(self, t, s_hi, e1, A, tau):
        """moments for the majorant (ii) at the node t, or None outside the safe range"""
        n = self.n
        mu = F(n, n - 1) * s_hi
        m2, a2 = mu - t * e1 * A, 1 - mu + t * e1 * (A / n - tau)
        if m2 <= F(1, 50) or a2 + m2 / n <= F(1, 200):
            return None
        rt = a2 / (m2 + a2)
        if rt > F(97, 100) or rt < F(-1, n) - F(1, 2000):
            return None
        return self.X.numer(m2, a2)

    def combine(self, s_hi, lam, eps, x0, x1, h, use2, taus=(F(1, 100),)):
        """kappa transforms of V = sum_{t>0} omega_t int xi^p w_t with the better majorant at each node (h: float weights of the types)"""
        c1 = self.case1(s_hi, lam)
        lin = {}
        for nm, hv in h.items():
            w = COUNT[nm] * hv
            for p, c in KAPPA[DEG[nm]].items():
                lin[p] = lin.get(p, 0.0) + w * c
        val = lambda v: sum(lin[p] * v[p].mid_float() for p in lin)
        V = {p: ZERO for p in PATS8}
        n2 = 0
        par = [(tau,) + self.params2(eps, x0, x1, tau) for tau in taus] if use2 else []
        for q, (t, w) in enumerate(zip(NODES[1:], OMEGA[1:])):
            v = c1[q]
            best = val(v)
            for tau, e1, A in par:
                u = self.node2(t, s_hi, e1, A, tau)
                if u is not None:
                    z = val(u)
                    if z < best:
                        best, v = z, u
                        n2 += 1
            for p in PATS8:
                assert v[p].gt0()
                V[p] = V[p] + v[p] * w
        self.V = V
        return {d: lin_iv(KAPPA[d], V) for d in DEGS}, n2
