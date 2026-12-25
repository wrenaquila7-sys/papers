"""Ball arithmetic for the paper "The simplex bound for coverings of spheres of dimensions five to ten".

Run with   python3 -I -B replay.py            (all n = 6, ..., 11; about ten minutes on one core)
or         python3 -I -B replay.py 6          (one value of n, the dimension of the ambient space; about 20 seconds for n = 6)

Requires python-flint (tested with 0.9.0) and numpy (used only for exact 64-bit integer matrices, with overflow assertions).
All inequalities are assertions on Arb balls: a comparison is true only if it holds for every pair of points of the two balls.
Floating point numbers are used to print diagnostics and where a bad value cannot make a wrong statement pass: to choose
the step of the trapezoidal sums (the error bound is evaluated for the step actually used), the references, the choice (i) or
(ii) of Lemma 11 and the first cell of s_M for a band, and to propose rational upper bounds, which are then verified on balls.
The numbers 1e-8 and 1e-9 added to such proposals are not error tolerances.

What is verified for each n (numbering of the paper):
  Part 1  Psi_*(1 - k/n^2) < n + k for 1 < k < n (Lemma 13, first part), the values Psi_*(1 - 1/n) = 2n and Psi_*(1 - 1/n^2) = n + 1
          of Lemma 3, and, in rational arithmetic, -1/2 < cos(theta) < 3/10 for 5/12 <= s <= s_n (proof of Theorem 1)
  Part 2  the concentration step on bands of s = sin^2 r: the hypotheses of Lemma 9 and Proposition 10 with Lambda = Psi_*(s),
          the constants b_f, the bound (13) on forty intervals of chi, and the bound (14)
  Part 3  the inequality (20) of Proposition 12 for all s_M allowed by Part 2 (Lemma 13, second part)

Names: h, H, D = h - c (called g in the paper), ell, L, k1 = kappa_1, k2 = kappa_2, psi. A final p means a derivative in h, and
psi2, ell2 are second derivatives. In reference(): T_nu and D_nu = kappa_2 - nu kappa_1 (called K_nu in the paper).
Q0, N: Gaussian measure of the regular cone and the sum of the measures of its projected facets, so Psi_* = N/Q0 by (2).
"""
import sys
import math
import time
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import numpy as np
from flint import arb, acb, ctx, arb_series

if not __debug__:
    raise SystemExit("assertions are disabled: run without -O")

ctx.prec = 160
ZERO, ONE, PI = arb(0), arb(1), arb.pi()
NCHI = 40                                                   # intervals of chi
# n: (right end s_n, mesh 1/M of the exit cosine, width of a band of s, cells per unit of s in Part 2, width of a cell of s_M in Part 3)
S_LO = Fraction(2, 5)
CONFIG = {
    6: (Fraction(17, 20), 1000, Fraction(1, 40), 2000, Fraction(1, 200)),
    7: (Fraction(87, 100), 1000, Fraction(1, 40), 2000, Fraction(1, 400)),
    8: (Fraction(89, 100), 1000, Fraction(1, 40), 2000, Fraction(1, 800)),
    9: (Fraction(9, 10), 2000, Fraction(1, 40), 2000, Fraction(1, 800)),
    10: (Fraction(91, 100), 4000, Fraction(1, 50), 4000, Fraction(1, 1600)),
    11: (Fraction(92, 100), 4000, Fraction(1, 50), 4000, Fraction(1, 1600)),
}


def q(num, den=1):
    return arb(num) / den


def f2a(x):
    return arb(x.numerator) / x.denominator


def hull(a, b):
    return a.union(b)


def lo(x):
    return x.lower()


def up(x):
    return x.upper()


def pm(r):
    """the ball [-r, r]"""
    r = r.abs_upper()
    return (-r).union(r)


# ---------------------------------------------------------------------------------------------------- regular simplices
class Regular:
    """P_k(rho) = probability that k standard normal variables with common correlation rho are all positive, by
      rho < 0:  P_k = 2^-k sqrt((1+(k-1)a)/(1-a)) E Re w(x1 Z)^k,  x1^2 = a/(2(1-a)),  a = -rho/(1+(k-2) rho),  w(x) = e^{-x^2} erfc(-ix)
      rho > 0:  P_k = E Phi(beta Z)^k,  beta^2 = rho/(1-rho)
    with the trapezoidal rule and its explicit error bound 2 M/(exp(2 pi b/h) - 1) for an integrand analytic in |Im z| < b."""
    ZM = 14                                                 # the sums are cut at |z| = 14, where |integrand| <= normal density

    def __init__(self):
        self.sets, self.cache = {}, {}
        self.tail = 3 * (-(arb(self.ZM) ** 2) / 2).exp()

    def nodes(self, strength):
        H = 8
        while (math.pi * H) ** 2 / (0.5 + strength) < 95 and H < 512:
            H *= 2
        if H not in self.sets:
            v = []
            for j in range(0, self.ZM * H + 1):
                z = q(j, H)
                w = (-(z * z) / 2).exp() / (2 * PI).sqrt() / H
                v.append((z, w if j == 0 else 2 * w))
            self.sets[H] = v
        return H, self.sets[H]

    @staticmethod
    def trap_error(H, bound):
        """4 bound(b) exp(-2 pi b H), smallest value over some b (each is valid once exp(2 pi b H) >= 2)"""
        best = None
        for b in (0.25, 0.5, 0.75, 1, 1.5, 2, 2.5, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 26, 32, 40, 50, 64):
            b = arb(b)
            e = 4 * bound(b) * (-2 * PI * b * H).exp()
            best = e if best is None or up(e) < up(best) else best
        return pm(best)

    def orth(self, k, rf):
        if k == 0:
            return ONE
        if k == 1 or rf == 0:
            return ONE / arb(2) ** k
        rho = f2a(rf)
        if k == 2:
            return q(1, 4) + rho.asin() / (2 * PI)
        if k == 3:
            return q(1, 8) + 3 * rho.asin() / (4 * PI)
        tot = ZERO
        if rf < 0:
            a = f2a(-rf / (1 + (k - 2) * rf))
            x2 = a / (2 * (1 - a))
            x1 = x2.sqrt()
            H, nodes = self.nodes(k * float(x2))
            for z, w in nodes:
                x = x1 * z
                tot += w * ((acb(1, x.erfi()) * (-x * x).exp()) ** k).real
            # |w(x)| <= 1 for Im x >= 0 and |w(x)| <= 1 + 2 exp((Im x)^2) for Im x < 0
            tot += self.trap_error(H, lambda b: (b * b / 2).exp() * (1 + 2 * (x2 * b * b).exp()) ** k) + pm(self.tail)
            return tot * ((1 + (k - 1) * a) / (1 - a)).sqrt() / arb(2) ** k
        b2 = rho / (1 - rho)
        be = b2.sqrt()
        H, nodes = self.nodes(k * float(b2) / 2)
        for z, w in nodes:
            u = (1 + (be * z / arb(2).sqrt()).erf()) / 2
            tot += w * (u ** k + (1 - u) ** k) / 2
        # |Phi(x + iy)| <= 1 + exp(y^2/2)
        return tot + self.trap_error(H, lambda b: (b * b / 2).exp() * (1 + (b2 * b * b / 2).exp()) ** k) + pm(self.tail)

    def QN(self, k, a):
        """(Q0, N) for the regular cone with k unit generators of inner product a (a Fraction)"""
        if (k, a) not in self.cache:
            if k < 2:
                v = (ONE, ZERO) if k == 0 else (q(1, 2), ONE)
            else:
                rho = -a / (1 + (k - 2) * a)
                v = (self.orth(k, rho), k * self.orth(k - 1, rho))
            self.cache[(k, a)] = v
        return self.cache[(k, a)]


class Radius:
    """regular simplex on S^{n-1} as a function of s = sin^2 r. Q0 and N increase with s (Lemma 3)."""
    def __init__(self, n, reg):
        self.n, self.reg = n, reg

    def a(self, s):
        return 1 - Fraction(self.n, self.n - 1) * s

    def acell(self, s0, s1):
        return hull(f2a(self.a(s0)), f2a(self.a(s1)))

    def cell(self, k, s0, s1):
        x, y = self.reg.QN(k, self.a(s0)), self.reg.QN(k, self.a(s1))
        return hull(x[0], y[0]), hull(x[1], y[1])

    def psi(self, s):
        Q, N = self.reg.QN(self.n, self.a(s))
        return N / Q

    def dpsi(self, s0, s1):
        """d Psi_*/ds on [s0, s1], from (4) and (3)"""
        n = self.n
        Q, N = self.cell(n, s0, s1)
        Q2, N2 = self.cell(n - 2, s0, s1)
        a = self.acell(s0, s1)
        dtheta = q(n, n - 1) / ((1 + (n - 2) * a) * ((1 + (n - 1) * a) * (1 + (n - 3) * a)).sqrt())
        return q(n * (n - 1), 4) / PI * (N2 - (N / Q) * Q2) / Q * dtheta


# ---------------------------------------------------------------------------------------------------- functions of the exit cosine
class Scalars:
    """the functions (5) on the mesh points i/M and enclosures on the mesh intervals of [cmin, 9/10]"""
    def __init__(self, n, cmin, M):
        self.n, self.M = n, M
        self.imin, self.imax = math.floor(cmin * M) - 1, 9 * M // 10
        self.omega = PI.sqrt() * q(n - 1, 2).gamma() / q(n, 2).gamma()
        self.node = {i: self.thin(q(i, M)) for i in range(self.imin, self.imax + 1)}
        self.box = {i: self.make_box(i) for i in range(self.imin, self.imax)}

    def values(self, c, h, H):
        n = self.n
        b2 = 1 - c * c
        D = h - c
        ell = h - q(n - 1, n) * c * h / H
        L = H * D / (h * b2)
        k1 = q(1, n) - q(n - 1, n) * c * D / b2 - L * ell
        k2 = q(1, n) - H * h + q(n - 1, n) * c * h
        return dict(c=c, h=h, H=H, D=D, ell=ell, L=L, k1=k1, k2=k2, psi=self.omega * (n - 1) * h / b2.sqrt() ** (n - 1))

    def derivs(self, v):
        """derivatives with respect to h, (7) of Lemma 6"""
        n = self.n
        c, h, H, D, ell, L, k2, psi = (v[x] for x in ('c', 'h', 'H', 'D', 'ell', 'L', 'k2', 'psi'))
        b2 = 1 - c * c
        cp = b2 / ((n - 1) * h * D)
        Dp = 1 - cp
        Hp = n * H * (H - c) / ((n - 1) * h * D)
        lp = -k2 / (H * D)
        Lp = L * (Hp / H + Dp / D - 1 / h + 2 * c * cp / b2)
        l2p = -q(n - 1, n) * (cp * D + c * Dp + 2 * c * c * cp * D / b2) / b2
        return dict(cp=cp, Hp=Hp, lp=lp, Lp=Lp, k1p=l2p - Lp * ell - L * lp, k2p=-Hp * ell - H * lp, psi1=psi / D,
                    psi2=psi * b2 / ((n - 1) * h * D ** 3), ell2=((H - c) * D - k2 * b2) / ((n - 1) * h * H * D ** 3))

    def thin(self, c):
        n = self.n
        b = (1 - c * c).sqrt()
        S = [c.acos(), 1 - c]                               # int_0^t sin^m, m = 0, 1, ...
        for m in range(2, n):
            S.append((-c * b ** (m - 1) + (m - 1) * S[m - 2]) / m)
        v = self.values(c, b ** (n - 1) / ((n - 1) * S[n - 2]), b ** n / (n * S[n - 1]))
        v.update(self.derivs(v))
        return v

    def make_box(self, i):
        """h and H increase with c; the other functions by the mean value theorem from the midpoint"""
        n, M = self.n, self.M
        a, b, m = self.node[i], self.node[i + 1], self.thin(q(2 * i + 1, 2 * M))
        c, h, H = (hull(a[x], b[x]) for x in ('c', 'h', 'H'))
        v = self.values(c, h, H)
        v['D'] = m['D'] + ((n - 1) * h * v['D'] / (1 - c * c) - 1) * (c - m['c'])
        for _ in range(3):
            d, dh, w = self.derivs(v), h - m['h'], dict(v)
            for f, fp in (('ell', 'lp'), ('L', 'Lp'), ('k1', 'k1p'), ('k2', 'k2p')):
                x = m[f] + d[fp] * dh
                w[f] = x if x.rad() < v[f].rad() else v[f]
            x = m['D'] + (1 - d['cp']) * dh
            w['D'] = x if x.rad() < v['D'].rad() else v['D']
            v = w
        v.update(self.derivs(v))
        return v


# ---------------------------------------------------------------------------------------------------- Part 2
def reference(n, sc, j, sp):
    """reference c_0 = j/M and band with right end sp: checks the conditions of Lemma 9 and returns C, k and the constants b_f"""
    M, r, W = sc.M, sc.node[j], 14
    c0, h, l, L, k1, H, lp, pp = (r[x] for x in ('c', 'h', 'ell', 'L', 'k1', 'H', 'lp', 'psi1'))
    C = pp / (l - h * lp)
    nu = f2a(Fraction(n, n - 1) * sp)
    im = math.floor((1 - 2 * sp) * M)
    assert sc.imin <= im <= j - W and j + W <= sc.imax
    rng = range(im, sc.imax)
    t = sc.node[sc.imax]                                    # the tail c >= c_t = 9/10
    ct, ct2 = t['c'], t['c'] ** 2
    kk = lo(t['psi'] * (1 + ct) / ((n - 1) * (1 - ct) ** 2))
    for i in rng:
        kk = kk.min(lo(sc.box[i]['psi2']))
    kk = lo(kk / 2)
    assert kk > 0 and lp < 0 and C > 0 and k1 > 0 and L > 0
    assert pp + 2 * kk * h > C * q(n + 1, 2 * n * n) / h

    def vec(v):
        return (v['ell'], v['L'], v['k1'], v['H'], v['H'] - nu * v['L'], v['k2'], v['k2'] - nu * v['k1'])

    def dvec(v):
        return (v['lp'], v['Lp'], v['k1p'], v['Hp'], v['Hp'] - nu * v['Lp'], v['k2p'], v['k2p'] - nu * v['k1p'])
    ref = vec(r)
    # tail: enclosures of Lemma 7 and P >= psi(c_t) - psi_0 + C (h_0/n - ell_0)
    Pt = t['psi'] - r['psi'] + C * (h / n - l)
    assert Pt > 0
    tv = dict(ell=hull(q(1, n), 1 / (n * ct)), L=hull(ct2 / (n + ct2), 1 / (n * ct)), k1=hull(ZERO, (n - (n - 2) * ct2) / (n * (n + ct2))),
              H=hull(ct, ONE), k2=hull(ZERO, (1 - ct) / n))
    out = [up((x - y).abs_upper() / Pt.sqrt()) for x, y in zip(vec(tv), ref)]
    # window |c - c_0| <= W/M: |f - f_0| <= sup|f'| |h - h_0| and P >= (inf psi'' + C h_0 inf ell'')(h - h_0)^2/2
    p2, l2 = arb(10 ** 9), arb(10 ** 9)
    for i in range(j - W, j + W):
        p2, l2 = p2.min(lo(sc.box[i]['psi2'])), l2.min(lo(sc.box[i]['ell2']))
    scale = ((p2 + C * h * l2.max(ZERO)) / 2).sqrt()
    for i in rng:
        v = sc.box[i]
        if j - W <= i < j + W:
            for k, x in enumerate(dvec(v)):
                out[k] = out[k].max(up(x.abs_upper() / scale))
        else:                                               # P is convex in h with minimum 0 at h_0: use the endpoint nearer to c_0
            z = sc.node[i if i >= j + W else i + 1]
            P = lo(z['psi'] - r['psi'] + C * (h * (z['ell'] - l) - l * (z['h'] - h)))
            assert P > 0
            rt = P.sqrt()
            for k, (x, y) in enumerate(zip(vec(v), ref)):
                out[k] = out[k].max(up((x - y).abs_upper() / rt))
    # T_nu and D_nu are affine in nu, so the values 0 and nu suffice
    return dict(C=C, h=h, l=l, L=L, k1=k1, lp=lp, psi=r['psi'], kk=kk, b=(out[0], out[1], out[2], out[3].max(out[4]), out[5].max(out[6])))


def concentration(n, sc, rad, s_hi, band, ncell):
    """for each band [s-, s+]: upper bounds R_j of (13) for chi in [j/40, (j+1)/40] and of the right side of (14), for all s in the band"""
    M, step = sc.M, 200 if sc.M == 1000 else 400
    guess = {j: float(1 - sc.node[j]['h'] / (n * sc.node[j]['ell'])) for j in range(-M // 4, 4 * M // 5, M // step) if j >= sc.imin + 20}
    bands, s = [], S_LO
    while s < s_hi:
        e = min(s + band, s_hi)
        R, disp, dmax, cache = [ZERO] * NCHI, ZERO, 0.0, {}
        N = math.ceil((e - s) * ncell)
        for i in range(N):
            a, b = s + (e - s) * i / N, s + (e - s) * (i + 1) / N
            m = (a + b) / 2
            j = min(guess, key=lambda k: abs(guess[k] - float(m)))
            if j not in cache:
                cache[j] = reference(n, sc, j, e)
            r = cache[j]
            C, h, l, L, k1 = r['C'], r['h'], r['l'], r['L'], r['k1']
            slope = rad.dpsi(a, b) + C * h * h / (1 - hull(f2a(a), f2a(b))) ** 2
            Delta = up(rad.psi(m) - n * r['psi'] + C * (h * h / (1 - f2a(m)) - n * h * l) + pm(slope.abs_upper() * f2a((b - a) / 2)))
            assert Delta > 0
            eta = (Delta / (r['kk'] - C * r['lp'])).sqrt() / h
            assert eta < 1
            el, eL, ek, eT, eD = (x * (Delta / (1 - eta)).sqrt() for x in r['b'])
            assert k1 > ek
            lam = 1 - f2a(a)
            disp = disp.max(up(lam * ((1 + Delta / (2 * C * h)) ** 2 - 1) + (((Delta / C).sqrt() + arb(n).sqrt() * el) / (n * l)) ** 2))
            for t in range(NCHI):
                x = hull(q(t, NCHI), q(t + 1, NCHI))
                beta = (k1 - ek) * (2 - q(n - 2, n) * x * x) + (n - 2) * L * l * x * x - arb(2 * (n - 2)).sqrt() * x * L * el
                assert beta > 0
                sg = (beta + eL * eL / 2).sqrt() - eL / arb(2).sqrt()
                assert sg > 0
                R[t] = R[t].max(up(eT / sg + arb(n - 2).sqrt() * x * eD / (n * sg * sg)))
            dmax = max(dmax, float(Delta))
        bands.append((s, e, R, disp))
        print('   s in [%.4f, %.4f]: Delta <= %.4f, R <= %.4f (chi = 0), %.4f (chi = 1/2), %.4f (chi = 1), s - s_M <= %.4f' %
              (float(s), float(e), dmax, float(R[0]), float(R[NCHI // 2]), float(R[-1]), float(disp)), flush=True)
        s = e
    return bands


# ---------------------------------------------------------------------------------------------------- Part 3: exact data
def set_partitions(k):
    if k == 0:
        yield []
        return
    for p in set_partitions(k - 1):
        for i in range(len(p)):
            yield p[:i] + [p[i] + [k - 1]] + p[i + 1:]
        yield p + [[k - 1]]


@lru_cache(None)
def blocks(ps):
    """product of power sums p_{ps[0]} p_{ps[1]} ... -> {sorted exponents: number of set partitions}"""
    out = {}
    for part in set_partitions(len(ps)):
        e = tuple(sorted((sum(ps[i] for i in b) for b in part), reverse=True))
        out[e] = out.get(e, 0) + 1
    return tuple(out.items())


def pmul(a, b):
    out = {}
    for x, c in a.items():
        for y, d in b.items():
            k = tuple(sorted(x + y, reverse=True))
            out[k] = out.get(k, 0) + c * d
    return out


def padd(*terms):
    out = {}
    for c, a in terms:
        for x, d in a.items():
            out[x] = out.get(x, 0) + c * d
    return out


def monomials(n, poly):
    """polynomial in the power sums of xi_1, ..., xi_n -> ((exponents, coefficient of E xi^exponents), ...) for a symmetric law"""
    out = {}
    for ps, c in poly.items():
        for e, mult in blocks(ps):
            f = math.prod(n - i for i in range(len(e)))
            if f:
                out[e] = out.get(e, 0) + c * mult * f
    return tuple((k, v) for k, v in out.items() if v)


class Forms:
    """|P_E B|^2, |P_L B|^2 and their squares as combinations of monomial moments, and the projected cubic tensors of (16)"""
    def __init__(self, n):
        self.n, F = n, Fraction
        O = {(1, 1): F(1, 2), (2,): F(-1, 2)}               # sum_{i<j} xi_i xi_j
        B2 = {(2, 2): F(1, 2), (4,): F(-1, 2)}              # |B|^2
        FB2 = {(2, 1, 1): F(1), (3, 1): F(-2), (4,): F(1)}  # sum_i xi_i^2 (S - xi_i)^2
        O2 = pmul(O, O)
        PL = padd((F(1, n - 2), FB2), (F(-4, n * (n - 2)), O2))
        PE = padd((F(1), B2), (F(-2, n * (n - 1)), O2), (F(-1), PL))
        self.dE, self.dL = n * (n - 3) // 2, n - 1
        self.E2, self.L2, self.E4, self.L4 = (monomials(n, p) for p in (PE, PL, pmul(PE, PE), pmul(PL, PL)))
        pairs = list(combinations(range(n), 2))
        N = len(pairs)
        inc = np.zeros((n, N), dtype=np.int64)
        for j, (a, b) in enumerate(pairs):
            inc[a, j] = inc[b, j] = 1
        J, sc = np.ones((N, N), dtype=np.int64), n * (n - 1) * (n - 2)
        mL = n * (n - 1) * (inc.T @ inc) - 4 * (n - 1) * J                   # sc P_L
        mE = sc * np.eye(N, dtype=np.int64) - 2 * (n - 2) * J - mL           # sc P_E
        assert (mL @ mL == sc * mL).all() and (mE @ mE == sc * mE).all() and (mL @ mE == 0).all()
        assert np.trace(mL) == sc * self.dL and np.trace(mE) == sc * self.dE
        code = np.zeros((N, N, N), dtype=np.int64)
        for i in range(N):
            e = inc.T[i][None, None, :] + inc.T[:, None, :] + inc.T[None, :, :]
            code[i] = (e == 1).sum(2) + 10 * (e == 2).sum(2) + 100 * (e == 3).sum(2)
        us = [int(u) for u in np.unique(code)]
        self.pats = [tuple([3] * (u // 100) + [2] * (u // 10 % 10) + [1] * (u % 10)) for u in us]
        X = np.stack([(code == u).astype(np.int64) for u in us], axis=-1)
        self.scale3, self.cub = sc ** 3, []
        assert int(np.abs(mE).max()) ** 3 * N ** 3 < 2 ** 62 and int(np.abs(mL).max()) ** 3 * N ** 3 < 2 ** 62
        for k in range(4):
            Y = np.tensordot(([mE] * (3 - k) + [mL] * k)[0], X, axes=(1, 0))
            Y = np.moveaxis(np.tensordot(([mE] * (3 - k) + [mL] * k)[1], Y, axes=(1, 1)), 0, 1)
            Y = np.moveaxis(np.tensordot(([mE] * (3 - k) + [mL] * k)[2], Y, axes=(1, 2)), 0, 2)
            rows, cnt = np.unique(Y.reshape(-1, len(us)), axis=0, return_counts=True)
            self.cub.append([(tuple(int(t) for t in r), int(m)) for r, m in zip(rows, cnt) if any(r)])
        self.mons = sorted(set([k for f in (self.E2, self.L2, self.E4, self.L4) for k, _ in f] + self.pats))


class Moments:
    """int over S_0 and over S_1 of xi^k exp(-xi^T G xi/2), G = mu Id + (1-mu) 1 1^T, from the base integrals by (19)"""
    def __init__(self, n, mu, base):
        self.n, self.mu, self.base, self.c = n, mu, base, {}

    def raw(self, k):
        if k in self.c:
            return self.c[k]
        m = len(k)
        if m == 0 or k[0] == 0:
            r = self.base[m]
        else:
            u = [k[0] - 1, *k[1:]]
            rows = []
            for i in range(m):
                if u[i] > 0:
                    v = self.raw(tuple(sorted([p - (i == j) for j, p in enumerate(u)], reverse=True)))
                    rows.append((u[i] * v[0], u[i] * v[1]))
                else:
                    v = self.raw(tuple(sorted(u[:i] + u[i + 1:], reverse=True)))
                    rows.append((v[0], v[1] - v[0]))
            f = (1 - self.mu) / (self.mu + m * (1 - self.mu))
            r = tuple((rows[0][t] - f * sum(x[t] for x in rows)) / self.mu for t in (0, 1))
        self.c[k] = r
        return r

    def mono(self, e):
        return self.raw(tuple(e) + (0,) * (self.n - len(e)))


NODES = [Fraction(k, 32) for k in range(16)] + [Fraction(k, 16) for k in range(8, 17)]


def interpolation_weights(nodes):
    """int_0^1 (1-t)^3/6 hat_k(t) dt for the hat functions of the nodes"""
    def part(a, b, p):                                      # int_a^b (1-t)^3 (t-p)/6 dt
        def f(u):
            return u ** 5 / 5 - (1 - p) * u ** 4 / 4
        return (f(1 - b) - f(1 - a)) / 6
    om = [Fraction(0)] * len(nodes)
    for k in range(len(nodes) - 1):
        a, b = nodes[k], nodes[k + 1]
        om[k + 1] += part(a, b, a) / (b - a)
        om[k] -= part(a, b, b) / (b - a)
    assert sum(om) == Fraction(1, 24) and all(x > 0 for x in om)
    return om


OMEGA = interpolation_weights(NODES)
NODES2 = [Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]       # for the second choice of U
OMEGA2 = interpolation_weights(NODES2)


class Expansion:
    ORDER = 6                                               # order of the Taylor models in mu

    def __init__(self, n, reg, rad):
        self.n, self.reg, self.rad, self.F = n, reg, rad, Forms(n)

    def base(self, a0, a1=None):
        """int_{S_j} exp(-Q/2) in dimensions n, n-2, ...: (2 pi)^{k/2} Q_j/sqrt(det), at a0 or enclosed for a between a0 and a1"""
        a = f2a(a0) if a1 is None else hull(f2a(a0), f2a(a1))
        mu, b = 1 - a, {}
        for k in range(self.n, -1, -2):
            if k == 0:
                b[0] = (ONE, ZERO)
                break
            Q, N = self.reg.QN(k, a0)
            if a1 is not None:
                Q, N = hull(Q, self.reg.QN(k, a1)[0]), hull(N, self.reg.QN(k, a1)[1])
            f = ((2 * PI) ** k).sqrt() / (mu ** (k - 1) * (1 + (k - 1) * a)).sqrt()
            b[k] = (f * Q, f * (N - k * Q))
        return mu, b

    def series(self, mu0, b0):
        """Taylor series in mu of the base integrals: d/dmu int e^{-Q/2} = int O e^{-Q/2} = C(k,2) int xi_1 xi_2 e^{-Q/2}"""
        K = self.ORDER
        ctx.cap = K + 1
        mu = arb_series([mu0, 1])
        b = {k: tuple(arb_series([x]) for x in v) for k, v in b0.items()}
        for _ in range(K):                                  # each pass makes one more coefficient correct
            T, nb = Moments(self.n, mu, b), {}
            for k, v in b0.items():
                if k < 2:
                    nb[k] = tuple(arb_series([x]) for x in v)
                    continue
                w = T.raw((1, 1) + (0,) * (k - 2))
                nb[k] = tuple(arb_series([v[t]] + [w[t][i] * q(k * (k - 1), 2) / (i + 1) for i in range(K)]) for t in (0, 1))
            b = nb
        return mu, b

    def constants(self, s0, s1):
        """enclosures for s_M in [s0, s1] of alpha_E, alpha_L, theta_0..theta_3, E_0|P B|^4 and a lower bound of int_{S_0} exp(-Q/2).
        alpha_E, alpha_L, E_0|P B|^4 and the entries of the projected cubic tensors are linear combinations of normalised moments.
        Each combination is formed on Taylor models (coefficients of degree < ORDER at the midpoint, the last coefficient enclosed
        on the whole cell) and closed at the end. theta_k is the norm of the closed entries divided by the square root of a dimension."""
        n, K, F = self.n, self.ORDER, self.F
        mu, b = self.base(self.rad.a((s0 + s1) / 2))
        muc, bc = self.base(self.rad.a(s0), self.rad.a(s1))
        C, J = Moments(n, *self.series(mu, b)), Moments(n, *self.series(muc, bc))
        rp = [ONE]
        for _ in range(K):
            rp.append(rp[-1] * (muc - mu))
        zero = (0,) * n
        ic, ij = [1 / x for x in C.raw(zero)], [1 / x for x in J.raw(zero)]
        E0, DD = {}, {}
        for e in F.mons:
            v, w = C.mono(e), J.mono(e)
            x0, x1, y0, y1 = v[0] * ic[0], v[1] * ic[1], w[0] * ij[0], w[1] * ij[1]
            d, f = x1 - x0, y1 - y0
            E0[e] = [x0[i] for i in range(K)] + [y0[K]]
            DD[e] = [d[i] for i in range(K)] + [f[K]]

        def close(terms):
            t = [ZERO] * (K + 1)
            for w, v in terms:
                for i in range(K + 1):
                    t[i] += w * v[i]
            return sum((x * y for x, y in zip(t, rp)), ZERO)
        aE = close([(f2a(c), DD[k]) for k, c in F.E2]) / (2 * F.dE)
        aL = close([(f2a(c), DD[k]) for k, c in F.L2]) / (2 * F.dL)
        pE, pL = close([(f2a(c), E0[k]) for k, c in F.E4]), close([(f2a(c), E0[k]) for k, c in F.L4])
        th = []
        for k in range(4):
            t = ZERO
            for row, m in F.cub[k]:
                t += m * close([(arb(y), DD[p]) for y, p in zip(row, F.pats) if y]) ** 2
            th.append(up((up(t) / (F.dE if k < 3 else F.dL)).sqrt() / (6 * F.scale3)))
        return dict(aE=lo(aE), aL=lo(aL), pE=up(pE), pL=up(pL), th=th, F0=lo(bc[n][0]))

    def quartic(self, m2, a2):
        """int_{S_0} |P B|^4 exp(-(m2 |xi|^2 + a2 S^2)/2) for the two projections; m2 >= 0, a2 rational"""
        n, out = self.n, []
        if m2 == 0:                                         # int xi^k e^{-l S^2/2} = prod k_i!/(n+7)! 2^{(n+8)/2-1} Gamma((n+8)/2) l^{-(n+8)/2}
            z = arb(2) ** (q(n + 8, 2) - 1) * q(n + 8, 2).gamma() / arb(math.factorial(n + 7)) * f2a(a2) ** (-q(n + 8, 2))
            for form in (self.F.E4, self.F.L4):
                out.append(f2a(sum(c * math.prod(math.factorial(x) for x in k) for k, c in form)) * z)
            return out
        d = m2 + a2                                         # rescale to unit diagonal
        T = Moments(n, *self.base(a2 / d))
        for form in (self.F.E4, self.F.L4):
            out.append(sum((f2a(c) * T.mono(k)[0] for k, c in form), ZERO) * f2a(d) ** (-q(n + 8, 2)))
        return out


def final_inequality(n, reg, rad, bands, width):
    """(20) for every band and every cell of s_M in [s- - (bound (14)), s+]"""
    X, store, worst_all = Expansion(n, reg, rad), {}, None
    dE, dL = X.F.dE, X.F.dL
    for s_, e_, R, disp in bands:
        # remainder constants, Lemma 11, for the weight e^{tU} with two choices of U >= W:
        #  (i)  U = (xi^T G_M xi - lam S^2)/2, lam = 1 - s+:  weight exp(-(m2 |xi|^2 + a2 S^2)/2), m2 = (1-t) mu, a2 = (1-t)(1-mu) + t lam
        #  (ii) U = (eps'/2)(A |xi - S 1/n|^2 + tau S^2):     m2 = mu - t eps' A,  a2 = 1 - mu + t eps' (A/n - tau)
        # both largest for mu = mu(s+) = n s+/(n-1); in (ii) eps' >= R(chi) and A >= Lam(chi) + (n-2) chi^2/(n^2 tau)
        mu2, lam = Fraction(n, n - 1) * e_, 1 - e_
        qE = qL = ZERO
        for t, w in zip(NODES[1:], OMEGA[1:]):
            v = X.quartic((1 - t) * mu2, (1 - t) * (1 - mu2) + t * lam)
            assert v[0] > 0 and v[1] > 0
            qE, qL = qE + f2a(w) * v[0], qL + f2a(w) * v[1]
        GR = 2
        choice = []
        for g0 in range(0, NCHI, GR):
            x0, x1 = Fraction(g0, NCHI), Fraction(g0 + GR, NCHI)
            eps1 = Fraction(max(float(R[j]) for j in range(g0, g0 + GR))).limit_denominator(10 ** 9) + Fraction(1, 10 ** 8)
            assert all(R[j] < f2a(eps1) for j in range(g0, g0 + GR))
            lam_chi = (q(2 * (n - 2)) / (n - 1)).sqrt() * (1 - q(n - 2, n) * f2a(x0) ** 2).sqrt()
            lam1 = Fraction(float(lam_chi)).limit_denominator(10 ** 9) + Fraction(1, 10 ** 8)
            assert lam_chi < f2a(lam1)

            def size(v):
                return (float(v[0]) / dE) ** 0.25 * math.sqrt(1 - float(x0) ** 2) + (float(v[1]) / dL) ** 0.25 * float(x1)
            best = (size((qE, qL)), qE, qL, f2a(OMEGA[0]))
            for tau in ((Fraction(1, 100), Fraction(1, 30), Fraction(1, 10), Fraction(1, 4)) if n >= 11 else ()):
                A = lam1 + Fraction(n - 2, n * n) * x1 * x1 / tau
                vE = vL = ZERO
                for t, w in zip(NODES2[1:], OMEGA2[1:]):
                    m2, a2 = mu2 - t * eps1 * A, 1 - mu2 + t * eps1 * (A / n - tau)
                    if m2 <= Fraction(1, 50) or a2 + m2 / n <= Fraction(1, 200):
                        vE = None
                        break
                    v = X.quartic(m2, a2)
                    vE, vL = vE + f2a(w) * v[0], vL + f2a(w) * v[1]
                # the choice between (i) and (ii) is a float heuristic; either choice gives a valid bound
                if vE is not None and vE > 0 and vL > 0 and size((vE, vL)) < best[0]:
                    best = (size((vE, vL)), vE, vL, f2a(OMEGA2[0]))
            choice.append(best[1:])
        first = math.floor((s_ - Fraction(float(disp) + 1e-9).limit_denominator(10 ** 9)) / width)
        assert first * width <= s_ and f2a(first * width) < f2a(s_) - disp
        worst = None
        for k in range(first, math.ceil(e_ / width)):
            a, b = k * width, (k + 1) * width
            if (a, b) not in store:
                store[(a, b)] = X.constants(a, b)
            c = store[(a, b)]
            th = c['th']
            assert c['aE'] > 0 and c['aL'] > 0
            for j in range(NCHI):
                cE, cL, w0 = choice[j // GR]
                fE, fL = up(w0 * c['pE'] + cE / c['F0']) / dE, up(w0 * c['pL'] + cL / c['F0']) / dL
                x, y = q(j, NCHI), q(j + 1, NCHI)
                cx = (1 - x * x).sqrt()
                lead = lo((c['aE'] * (1 - x * x) + c['aL'] * x * x).min(c['aE'] * (1 - y * y) + c['aL'] * y * y))
                C3 = th[0] * cx ** 3 + 3 * th[1] * cx ** 2 * y + 3 * th[2] * cx * y ** 2 + th[3] * y ** 3
                C4 = (fE.sqrt().sqrt() * cx + fL.sqrt().sqrt() * y) ** 4
                val = lo(lead - R[j] * C3 - R[j] ** 2 * C4)
                assert val > 0
                rel = float(val) / float(lead)
                if worst is None or rel < worst[0]:
                    worst = (rel, float(a), j / NCHI)
        print('   band [%.4f, %.4f], s_M from %.4f: left side of (20) at least %.3f of its leading term (s_M = %.4f, chi = %.3f)' %
              (float(s_), float(e_), float(first * width), *worst), flush=True)
        worst_all = worst if worst_all is None or worst[0] < worst_all[0] else worst_all
    return worst_all


def run(n):
    t0 = time.time()
    s_hi, M, band, ncell, width = CONFIG[n]
    reg = Regular()
    rad = Radius(n, reg)
    print('n = %d (sphere S^%d), s_n = %s' % (n, n - 1, s_hi))
    print(' Part 1: count bound, special values, dihedral angle')
    assert (rad.psi(1 - Fraction(1, n)) - 2 * n).abs_upper() < arb('1e-30') and (rad.psi(1 - Fraction(1, n * n)) - (n + 1)).abs_upper() < arb('1e-20')
    gaps = [n + k - rad.psi(1 - Fraction(k, n * n)) for k in range(2, n)]
    assert all(g > 0 for g in gaps) and s_hi > 1 - Fraction(1, n)
    # the dihedral angle: cos(theta) = a/(1 + (n-2) a) increases with a, which decreases with s
    def cos_theta(s):
        a = 1 - Fraction(n, n - 1) * s
        return a / (1 + (n - 2) * a)
    assert cos_theta(Fraction(5, 12)) < Fraction(3, 10) and cos_theta(s_hi) > Fraction(-1, 2)
    assert f2a(Fraction(3, 10)) < (arb(5).sqrt() - 1) / 4
    print('   Psi_*(1/2) = %.6f, smallest n + k - Psi_*(1 - k/n^2) for 1 < k < n: %.4f' % (float(rad.psi(Fraction(1, 2))), min(float(g) for g in gaps)))
    print(' Part 2: concentration')
    sc = Scalars(n, 1 - 2 * s_hi, M)
    bands = concentration(n, sc, rad, s_hi, band, ncell)
    print(' Part 3: final inequality')
    w = final_inequality(n, reg, rad, bands, width)
    r0 = max(float(b[2][0]) for b in bands)
    d0 = max(float(b[3]) for b in bands)
    print(' PASS n = %d: largest R(0) %.4f, largest s - s_M %.4f, smallest margin %.4f of the leading term (%.0f s)' % (n, r0, d0, w[0], time.time() - t0), flush=True)
    return n, s_hi, r0, d0, min(float(g) for g in gaps), w[0]


if __name__ == '__main__':
    dims = [int(x) for x in sys.argv[1:]] or sorted(CONFIG)
    table = [run(n) for n in dims]
    print('\n n   s_n     R(0)    s - s_M   count gap   margin')
    for row in table:
        print('%2d   %-6s  %.4f   %.4f    %.4f      %.4f' % (row[0], row[1], *row[2:]))
    print('ALL INEQUALITIES VERIFIED for n in', dims)
