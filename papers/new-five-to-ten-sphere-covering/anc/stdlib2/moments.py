# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""Orthant moments of the regular Gaussian weight by integration by parts ((19) of the paper).

M_j(kappa) = int_{S_j^(m)} xi^kappa exp(-xi^T G xi/2) dxi, G = mu Id + (1-mu) 1 1^T of size m, S_0 the open positive orthant,
S_1 the union of the m orthants with exactly one negative coordinate.  Integrating by parts in xi_i,
  sum_l G_il M_j(k + e_l) = k_i M_j(k - e_i)                       if k_i > 0,
                          = M_j^(m-1)(k without i) - M_{j-1}^(m-1)(k without i)   if k_i = 0   (M_{-1} = 0),
and since G = mu Id + (1-mu) 1 1^T:  sum_l M(k+e_l) = sum_i r_i / (mu + m(1-mu)),  M(k+e_i) = (r_i - (1-mu) sum_l M(k+e_l))/mu.
Only all-zero exponent vectors in dimensions m = n, n-2, ... are needed as base values:
  M_0^(m)(0) = (2 pi)^{m/2} Q0(m,a)/sqrt(det G_m),  M_1^(m)(0) = (2 pi)^{m/2} (N(m,a) - m Q0(m,a))/sqrt(det G_m),
  det G_m = mu^{m-1} (1 + (m-1) a),  a = 1 - mu.
The arithmetic type is generic (Jet or I)."""
from fractions import Fraction as F
from iv import I, cv, PI
from jets import Jet

def two_pi_pow(m):
    """(2 pi)^{m/2}"""
    tp = PI * 2
    r = cv(1)
    for _ in range(m // 2):
        r = r * tp
    if m % 2:
        r = r * tp.sqrt()
    return r

def theta_prime_jet(m, a):
    """theta_m'(a) = -1/((1+(m-2)a) sqrt((1+(m-1)a)(1+(m-3)a))) as a jet in a"""
    A = a * (m - 2) + 1
    B = a * (m - 1) + 1
    C = a * (m - 3) + 1
    return -(Jet.const(1, len(a.c) - 1) / (A * (B * C).sqrt()))

def qn_jets(fam, n, a_lo, a_hi, K):
    """jets of Q0(m, .) and N(m, .) for m = n, n-2, ... at the base point a (a_lo == a_hi) or over [a_lo, a_hi]"""
    if a_lo == a_hi:
        a = Jet.var(F(a_lo), K)
    else:
        a = Jet(([I(cv(F(a_lo)).lo, cv(F(a_hi)).hi), cv(1)] + [I(0, 0)] * (K - 1))[:K + 1])
    m0 = n % 2
    if m0 == 0:
        Q, N = (Jet.const(1, K), Jet.const(0, K))
    else:
        Q, N = (Jet.const(F(1, 2), K), Jet.const(1, K))
    out = {m0: (Q, N)}
    for m in range(m0 + 2, n + 1, 2):
        th = theta_prime_jet(m, a)
        kap = cv(F(m * (m - 1), 4)) / PI
        q0, n0 = fam.QN(m, a_lo)
        if a_lo != a_hi:
            q1, n1 = fam.QN(m, a_hi)
            q0, n0 = (q0.hull(q1), n0.hull(n1))
        Q = (Q * th * kap).integrate(q0)
        N = (N * th * kap).integrate(n0)
        out[m] = (Q, N)
    return (out, a)

def base_values(n, qn, a):
    """base integrals as jets: {m: (M0, M1)}"""
    mu = 1 - a
    out = {}
    for m, (Q, N) in qn.items():
        if m == 0:
            K = len(a.c) - 1
            out[0] = (Jet.const(1, K), Jet.const(0, K))
            continue
        det = mu
        for _ in range(m - 2):
            det = det * mu
        if m == 1:
            det = Jet.const(1, len(a.c) - 1)
        else:
            det = det * (a * (m - 1) + 1)
        f = two_pi_pow(m) * (Jet.const(1, len(a.c) - 1) / det.sqrt()) if m > 1 else Jet.const(two_pi_pow(1), len(a.c) - 1)
        out[m] = (f * Q, f * (N - Q * m))
    return out

class Recursion:

    def __init__(self, n, mu, base, with_s1=True):
        """mu: Jet or I; base: {m: (M0, M1)} for m = n, n-2, ...; with_s1=False skips S_1"""
        self.n, self.mu, self.base, self.s1 = (n, mu, base, with_s1)
        self.omu = 1 - mu
        self.den = {}
        self.cache = {}
        self.zero = mu * 0
        self.one = mu * 0 + 1

    def denom(self, m):
        if m not in self.den:
            self.den[m] = self.mu + self.omu * m
        return self.den[m]

    def M(self, kap):
        kap = tuple(sorted(kap, reverse=True))
        r = self.cache.get(kap)
        if r is not None:
            return r
        m = len(kap)
        if m == 0:
            r = (self.one, self.zero)
        elif kap[0] == 0:
            r = self.base[m]
        else:
            k = list(kap)
            k[0] -= 1
            groups = {}
            for i, v in enumerate(k):
                groups.setdefault(v, []).append(i)
            r_first = None
            tot0 = tot1 = None
            for v, idx in groups.items():
                i = idx[0]
                if v > 0:
                    kk = list(k)
                    kk[i] -= 1
                    x0, x1 = self.M(kk)
                    r0, r1 = (x0 * v, x1 * v if self.s1 else None)
                else:
                    kk = k[:i] + k[i + 1:]
                    x0, x1 = self.M(kk)
                    r0, r1 = (x0, x1 - x0 if self.s1 else None)
                mult = len(idx)
                t0 = r0 * mult
                tot0 = t0 if tot0 is None else tot0 + t0
                if self.s1:
                    t1 = r1 * mult
                    tot1 = t1 if tot1 is None else tot1 + t1
                if 0 in idx:
                    r_first = (r0, r1)
            d = self.denom(m)
            S0 = tot0 / d
            res0 = (r_first[0] - self.omu * S0) / self.mu
            if self.s1:
                S1 = tot1 / d
                res1 = (r_first[1] - self.omu * S1) / self.mu
            else:
                res1 = None
            r = (res0, res1)
        self.cache[kap] = r
        return r

    def mono(self, pattern):
        """moment for an exponent pattern (padded to dimension n)"""
        return self.M(tuple(pattern) + (0,) * (self.n - len(pattern)))
