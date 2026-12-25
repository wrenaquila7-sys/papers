# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""Part 3: the final inequality (20) of Proposition 12 on each band, for every s_M in [s- - delta+, s+].

On a cell of s_M every needed quantity is computed as a jet in a = 1 - n s_M/(n-1): at the midpoint (point) and over
the whole cell (interval base point), and closed by Taylor's formula with the Lagrange remainder (close_tm).
  alpha_A = D|P_A B|^2/(2 d_A)  (lower bound),  theta_k = sqrt(D^T G_k D) (upper),  E_0|P_A B|^4 (upper),
  F0 = int_{S_0} exp(-xi^T G_M xi/2) (lower).
The remainder constants f_A of (18) use, for nodes t_k > 0, the numerators at mu = n s+/(n-1), lambda' = 1 - s+
(choice (i)), or choice (ii) with eps' >= R+, A >= the bound of Lemma 11 (ii), and the actual F0 in the denominator.
"""
from fractions import Fraction as F
import math
import time
from iv import I, cv, frac, PI
from jets import Jet, close_tm
from moments import qn_jets, base_values, Recursion, two_pi_pow
from pattern import load_or_make

def hat_weights(nodes):
    """omega_k = int_0^1 (1-t)^3/6 hat_k(t) dt, exactly"""

    def integ(p, q, lo, hi):
        coeffs = [F(1), F(-3), F(3), F(-1)]
        poly = [F(0)] * 5
        for i, c in enumerate(coeffs):
            poly[i] += c * p
            poly[i + 1] += c * q
        tot = F(0)
        for i, c in enumerate(poly):
            tot += c * (F(hi) ** (i + 1) - F(lo) ** (i + 1)) / (i + 1)
        return tot / 6
    om = [F(0)] * len(nodes)
    for k in range(len(nodes) - 1):
        a, b = (F(nodes[k]), F(nodes[k + 1]))
        om[k + 1] += integ(-a / (b - a), 1 / (b - a), a, b)
        om[k] += integ(b / (b - a), -1 / (b - a), a, b)
    assert sum(om) == F(1, 24) and all((x > 0 for x in om))
    return om
NODES1 = [F(k, 32) for k in range(16)] + [F(k, 16) for k in range(8, 17)]
OMEGA1 = hat_weights(NODES1)
NODES2 = [F(0), F(1, 8), F(1, 4), F(1, 2), F(3, 4), F(1)]
OMEGA2 = hat_weights(NODES2)

def half_power(x, k2):
    """x^(k2/2) for an interval x > 0 and an integer k2 (may be negative)"""
    r = x ** (abs(k2) // 2) if abs(k2) >= 2 else cv(1)
    if abs(k2) % 2:
        r = r * x.sqrt()
    return 1 / r if k2 < 0 else r

class Expansion:

    def __init__(self, n, fam, folder, K=3, log=print):
        self.n, self.fam, self.K = (n, fam, K)
        t0 = time.time()
        self.pd = load_or_make(n, folder)
        log('   exact projection data for n=%d ready (%.1f s)' % (n, time.time() - t0))
        self.dE, self.dL = (n * (n - 3) // 2, n - 1)
        self.pats4 = sorted(set(self.pd['quad']['E']) | set(self.pd['quad']['L']), reverse=True)
        self.pats6 = self.pd['pats6']
        self.pats8 = sorted(set(self.pd['quart']['E']) | set(self.pd['quart']['L']), reverse=True)
        assert self.pd['cub'] == self.pd['cub_alt']

    def jets(self, a_lo, a_hi):
        n, K = (self.n, self.K)
        qn, aj = qn_jets(self.fam, n, a_lo, a_hi, K)
        base = base_values(n, qn, aj)
        rec = Recursion(n, 1 - aj, base)
        z0 = base[n]
        inv0, inv1 = (Jet.const(1, K) / z0[0], Jet.const(1, K) / z0[1])
        Dm = {}
        for p in set(self.pats4) | set(self.pats6):
            m0, m1 = rec.mono(p)
            Dm[p] = m1 * inv1 - m0 * inv0
        E0 = {p: rec.mono(p)[0] * inv0 for p in self.pats8}
        out = {}
        for A, d in (('E', self.dE), ('L', self.dL)):
            acc = None
            for p, c in self.pd['quad'][A].items():
                t = Dm[p] * c
                acc = t if acc is None else acc + t
            out['a' + A] = acc / (2 * d)
            acc = None
            for p, c in self.pd['quart'][A].items():
                t = E0[p] * c
                acc = t if acc is None else acc + t
            out['q' + A] = acc
        D6 = [Dm[p] for p in self.pats6]
        for k in range(4):
            G = self.pd['cub'][k]
            acc = None
            for i in range(len(D6)):
                row = None
                for j in range(len(D6)):
                    if G[i][j] != 0:
                        t = D6[j] * G[i][j]
                        row = t if row is None else row + t
                if row is not None:
                    t = D6[i] * row
                    acc = t if acc is None else acc + t
            out['th%d' % k] = acc
        out['F0'] = z0[0]
        return out

    def cell(self, s0, s1):
        """constants for s_M in [s0, s1]"""
        n = self.n
        a0, a1 = (1 - F(n, n - 1) * s1, 1 - F(n, n - 1) * s0)
        am = (a0 + a1) / 2
        jm = self.jets(am, am)
        jc = self.jets(a0, a1)
        half = (a1 - a0) / 2
        c = {k: close_tm(jm[k], jc[k], half) for k in jm}
        th = []
        for k in range(4):
            t2 = c['th%d' % k].upper()
            if t2.hi < 0:
                raise AssertionError('negative theta^2')
            th.append(I(0, max(t2.hi, 0)).upper().sqrt().upper())
        return dict(aE=c['aE'].lower(), aL=c['aL'].lower(), qE=c['qE'].upper(), qL=c['qL'].upper(), th=th, F0=c['F0'].lower(), raw=c)

    def numer(self, m2, a2):
        """int_{S_0} |P_A B|^4 exp(-(m2 |xi|^2 + a2 S^2)/2) for A = E, L (m2 >= 0, Fractions)"""
        n = self.n
        if m2 == 0:
            if (n + 8) % 2 == 0:
                g = cv(math.factorial((n + 8) // 2 - 1))
            else:
                m = (n + 7) // 2
                g = PI.sqrt() * F(math.factorial(2 * m), 4 ** m * math.factorial(m))
            z = half_power(cv(2), n + 6) * g / math.factorial(n + 7) * half_power(cv(F(a2)), -(n + 8))
            out = []
            for A in 'EL':
                tot = F(0)
                for p, c in self.pd['quart'][A].items():
                    tot += c * math.prod((math.factorial(x) for x in p))
                out.append(z * tot)
            return out
        d = F(m2) + F(a2)
        ap = F(a2) / d
        qn, aj = qn_jets(self.fam, n, ap, ap, 0)
        base = base_values(n, qn, aj)
        rec = Recursion(n, 1 - aj, base, with_s1=False)
        sc = half_power(cv(d), -(n + 8))
        out = []
        for A in 'EL':
            acc = I(0, 0)
            for p, c in self.pd['quart'][A].items():
                acc = acc + rec.mono(p)[0].c[0] * c
            out.append(acc * sc)
        return out

    def numer_case1(self, sp):
        n = self.n
        mu2, lam = (F(n, n - 1) * F(sp), 1 - F(sp))
        vE, vL = (I(0, 0), I(0, 0))
        for t, w in zip(NODES1[1:], OMEGA1[1:]):
            m2, a2 = ((1 - t) * mu2, (1 - t) * (1 - mu2) + t * lam)
            e, l = self.numer(m2, a2)
            assert e.gt0() and l.gt0()
            vE, vL = (vE + e * w, vL + l * w)
        return (vE.upper(), vL.upper(), OMEGA1[0])

    def numer_case2(self, sp, eps1, A, tau):
        """case (ii) on the nodes NODES2; None if a node leaves the safe range"""
        n = self.n
        mu2 = F(n, n - 1) * F(sp)
        vE, vL = (I(0, 0), I(0, 0))
        for t, w in zip(NODES2[1:], OMEGA2[1:]):
            m2, a2 = (mu2 - t * eps1 * A, 1 - mu2 + t * eps1 * (A / n - tau))
            if m2 <= F(1, 50) or a2 + m2 / n <= F(1, 200):
                return None
            d = m2 + a2
            if a2 / d > F(97, 100) or a2 / d < self.fam_lo:
                return None
            e, l = self.numer(m2, a2)
            if not (e.gt0() and l.gt0()):
                return None
            vE, vL = (vE + e * w, vL + l * w)
        return (vE.upper(), vL.upper(), OMEGA2[0])

def final_inequality(n, X, bands, width, NCHI=40, use_case2=False, log=print):
    store = {}
    worst_all = None
    dE, dL = (X.dE, X.dL)
    X.fam_lo = F(-1, 20)
    for band in bands:
        s_, e_, R, disp = (band['s0'], band['s1'], band['Rint'], band['disp'])
        t0 = time.time()
        cE, cL, w0 = X.numer_case1(e_)
        choice = [(cE, cL, w0, 'i')] * NCHI
        if use_case2:
            GR = 2
            choice = []
            for g0 in range(0, NCHI, GR):
                x0, x1 = (F(g0, NCHI), F(g0 + GR, NCHI))
                epsmax = max((R[j].fhi() for j in range(g0, g0 + GR)))
                eps1 = F(math.ceil(epsmax * 10 ** 8) + 1, 10 ** 8)
                assert all((R[j].hi < cv(eps1).lo for j in range(g0, g0 + GR)))
                lamchi = (cv(F(2 * (n - 2), n - 1)) * (1 - cv(F(n - 2, n)) * cv(x0) ** 2)).sqrt()
                lam1 = F(math.ceil(lamchi.fhi() * 10 ** 8) + 1, 10 ** 8)
                assert lamchi.hi < cv(lam1).lo

                def size(vE, vL):
                    return (vE.fhi() / dE) ** 0.25 * math.sqrt(1 - float(x0) ** 2) + (vL.fhi() / dL) ** 0.25 * float(x1)
                best = (size(cE, cL), cE, cL, w0, 'i')
                for tau in (F(1, 100), F(1, 30), F(1, 10), F(1, 4)):
                    A = lam1 + F(n - 2, n * n) * x1 * x1 / tau
                    r = X.numer_case2(e_, eps1, A, tau)
                    if r is not None and size(r[0], r[1]) < best[0]:
                        best = (size(r[0], r[1]), r[0], r[1], r[2], 'ii tau=%s' % tau)
                choice += [best[1:]] * GR
        lo_s = s_ - F(math.ceil(disp.fhi() * 10 ** 9) + 1, 10 ** 9)
        assert cv(lo_s).hi < (cv(s_) - disp).lo
        first = math.floor(lo_s / width)
        last = math.ceil(e_ / width)
        worst = None
        for k in range(first, last):
            a, b = (k * width, (k + 1) * width)
            if (a, b) not in store:
                store[a, b] = X.cell(a, b)
            c = store[a, b]
            th = c['th']
            if not (c['aE'].gt0() and c['aL'].gt0()):
                raise AssertionError('alpha not positive at s_M in [%s, %s]' % (a, b))
            for j in range(NCHI):
                cE_, cL_, w0_, kind = choice[j]
                fE = ((c['qE'] * w0_ + cE_ / c['F0']) / dE).upper()
                fL = ((c['qL'] * w0_ + cL_ / c['F0']) / dL).upper()
                x, y = (cv(F(j, NCHI)), cv(F(j + 1, NCHI)))
                cx = (1 - x * x).sqrt().upper()
                y = y.upper()
                lead = (c['aE'] * (1 - x * x) + c['aL'] * x * x).mini(c['aE'] * (1 - y * y) + c['aL'] * y * y).lower()
                C3 = th[0] * cx ** 3 + th[1] * cx * cx * y * 3 + th[2] * cx * y * y * 3 + th[3] * y ** 3
                C4 = (fE.sqrt().sqrt() * cx + fL.sqrt().sqrt() * y) ** 4
                Rj = R[j].upper()
                val = lead - Rj * C3 - Rj * Rj * C4
                if not val.gt0():
                    raise AssertionError('final inequality fails: n=%d band [%s,%s] s_M [%s,%s] chi %d/40 val %r' % (n, s_, e_, a, b, j, val))
                rel = val.flo() / lead.fhi()
                if worst is None or rel < worst[0]:
                    worst = (rel, float(a), j / NCHI, kind)
        log('   band [%.4f, %.4f], s_M from %.4f: left side of (e:final) >= %.3f of its leading term (s_M=%.4f, chi=%.3f, U case %s) [%.0f s]' % (float(s_), float(e_), float(first * width), worst[0], worst[1], worst[2], worst[3], time.time() - t0))
        if worst_all is None or worst[0] < worst_all[0]:
            worst_all = worst
    return (worst_all, store)
