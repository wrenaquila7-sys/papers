#!/usr/bin/env python3
"""Rigorous evaluation of the four terms in the monotonicity margin of the simplicial packing density
delta_d of the regular hyperbolic d-simplex (Marshall's conjecture).

Everything is integer arithmetic.  A real number is enclosed in an interval [lo, hi] / 2^P with Python
integers lo <= hi, every operation rounds the lower end down and the upper end up.  No floating point
enters any certified inequality (floats are used only to print).

Notation (see Section 1 of the note second_verification.pdf):  n = d+1, k = (d-1)/n,
    m(x) = 2d - (d-1)x,  y(x) = n x / m,  y'(x) = 2 d n / m^2,
    A(y) = sum a_i y^i,           a_i = a_{i-1} (2i-1)/(d+2i),               A(1) = d/(d-1),
    B(x) = sum b_i x^i,           b_i = (n/2)_i / i! * E Y_d^i,
    L(x) = sum (-1)^i (d/2)_i/i! c^i E Y_{d-1}^i,     c = (1-x) k,
    L'(x) = (d k/2) sum (-1)^i (d/2+1)_i/i! c^i E Y_{d-1}^{i+1},
    margin(x) = T1 + T2 + T3 - G,  T1 = (d-1)/m,  T2 = (2A'(y)/A(y)) y',  T3 = 2L'/L,  G = 2B'/B.
Y_j is the squared norm of a uniform point of the regular Euclidean j-simplex of circumradius one.
"""
from fractions import Fraction
if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")

P = 384                      # bits after the binary point
ONE = 1 << P


def fl(num, den):            # floor(num/den * 2^P), den > 0
    return (num << P) // den


def ce(num, den):            # ceil(num/den * 2^P), den > 0
    return -((-num << P) // den)


class IV:
    """Closed interval [lo, hi] / 2^P with outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi, "empty interval"
        self.lo = lo
        self.hi = hi

    @staticmethod
    def q(num, den=1):
        assert den > 0
        return IV(fl(num, den), ce(num, den))

    @staticmethod
    def frac(f):
        f = Fraction(f)
        return IV.q(f.numerator, f.denominator)

    def __add__(self, o):
        o = _c(o)
        return IV(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __sub__(self, o):
        o = _c(o)
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return _c(o) - self

    def __mul__(self, o):
        o = _c(o)
        c = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(min(c) >> P, -((-max(c)) >> P))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = _c(o)
        assert o.lo > 0, "division by an interval that is not strictly positive"
        lo = min((self.lo << P) // o.lo, (self.lo << P) // o.hi)
        hi = max(-((-self.hi << P) // o.lo), -((-self.hi << P) // o.hi))
        return IV(lo, hi)

    def __rtruediv__(self, o):
        return _c(o) / self

    def __pow__(self, e):
        assert isinstance(e, int) and e >= 0
        r = IV(ONE, ONE)
        b = self
        while e:
            if e & 1:
                r = r * b
            e >>= 1
            if e:
                b = b * b
        return r

    def lo_f(self):
        return self.lo / ONE

    def hi_f(self):
        return self.hi / ONE

    def __repr__(self):
        return "[%.12g, %.12g]" % (self.lo_f(), self.hi_f())


def _c(o):
    if isinstance(o, IV):
        return o
    if isinstance(o, int):
        return IV(o << P, o << P)
    if isinstance(o, Fraction):
        return IV.frac(o)
    raise TypeError(type(o))


# ---------------------------------------------------------------------------------------------------
# Moments of Y_j.  Recursion (uniform point = centre + s * (uniform point of a uniform facet - centre),
# s with density j s^(j-1), the facet is a regular (j-1)-simplex of circumradius sqrt(1-1/j^2) at
# distance 1/j):   Y_j = s^2 (1 + (j^2-1) Y_{j-1}) / j^2,   hence
#     E Y_j^i = j/(j+2i) * sum_l C(i,l) (1-1/j^2)^l (1/j^2)^(i-l) E Y_{j-1}^l .
# The weights form the Binomial(i, 1-1/j^2) law, so all quantities stay in [0,1].
# ---------------------------------------------------------------------------------------------------
def moments(jmax, K):
    """Return dict j -> (lo, hi) lists of length K+1 enclosing E Y_j^i * 2^P, for j = 0..jmax."""
    lo = [ONE] + [0] * K     # Y_0 = 0
    hi = [ONE] + [0] * K
    out = {0: (lo, hi)}
    for j in range(1, jmax + 1):
        j2 = j * j
        a_lo, a_hi = fl(1, j2), ce(1, j2)
        b_lo, b_hi = fl(j2 - 1, j2), ce(j2 - 1, j2)
        r_lo = [ONE]
        r_hi = [ONE]
        nlo = [ONE]
        nhi = [ONE]
        plo, phi = lo, hi
        for i in range(1, K + 1):
            # row i of the binomial weights from row i-1
            new_lo = [0] * (i + 1)
            new_hi = [0] * (i + 1)
            new_lo[0] = (a_lo * r_lo[0]) >> P
            new_hi[0] = -((-(a_hi * r_hi[0])) >> P)
            for l in range(1, i):
                new_lo[l] = (a_lo * r_lo[l] + b_lo * r_lo[l - 1]) >> P
                new_hi[l] = -((-(a_hi * r_hi[l] + b_hi * r_hi[l - 1])) >> P)
            new_lo[i] = (b_lo * r_lo[i - 1]) >> P
            new_hi[i] = -((-(b_hi * r_hi[i - 1])) >> P)
            r_lo, r_hi = new_lo, new_hi
            s_lo = 0
            s_hi = 0
            for l in range(i + 1):
                s_lo += r_lo[l] * plo[l]
                s_hi += r_hi[l] * phi[l]
            t_lo = s_lo >> P
            t_hi = -((-s_hi) >> P)
            nlo.append((j * t_lo) // (j + 2 * i))
            nhi.append(-((-(j * t_hi)) // (j + 2 * i)))
        lo, hi = nlo, nhi
        out[j] = (lo, hi)
    return out


def mom_iv(mom, j, i):
    return IV(mom[j][0][i], mom[j][1][i])


# ---------------------------------------------------------------------------------------------------
# The tail of B'(1)
# ---------------------------------------------------------------------------------------------------
SQRT_PI_LO = Fraction(17724, 10000)     # 1.7724^2 = 3.14140176 < pi
assert SQRT_PI_LO ** 2 < Fraction(314159, 100000)


def gamma_lower(p):
    """Rational lower bound for Gamma(p), p a positive integer or half-integer (Fraction)."""
    p = Fraction(p)
    if p.denominator == 1:
        r = Fraction(1)
        for t in range(1, int(p)):
            r *= t
        return r
    assert p.denominator == 2
    r = SQRT_PI_LO                      # Gamma(1/2) = sqrt(pi)
    t = Fraction(1, 2)
    while t < p:
        r *= t
        t += 1
    return r


def tail_Bprime_at_one(d, K, mom=None):
    """Upper bound for sum_{i>K} i b_i (the tail of B'(1)), returns (best, dict of candidates)."""
    n = d + 1
    p = Fraction(n, 2)
    cands = {}
    # (a) crude: E Y_d^i <= (i+1)!/(n+1)_i, sum_{i>=1} i(i+1)(n/2)_i/(n+1)_i = 8n(n-1)/((n-2)(n-4)) for n > 4
    if n > 4:
        part = Fraction(0)
        ratio = Fraction(1)
        for i in range(0, K + 1):
            part += i * (i + 1) * ratio
            ratio = ratio * (p + i) / (n + 1 + i)
        total = Fraction(8 * n * (n - 1), (n - 2) * (n - 4))
        assert total > part
        cands["crude"] = total - part
    # (b) vertex bound: with eps = 1 - max lambda,  Y <= 1 - kappa eps (1-eps) (eps <= 1/2), Y <= (d-1)/(2d) otherwise,
    #     P(eps <= e) = n e^d for e <= 1/2.  With e0 = 1/10:
    #     E Y^i <= A i^(-d) + n 2^(-d) g0^i + q0^i,  A = n d! (d/(2n(1-e0)))^d, g0 = 1 - kappa e0 (1-e0), q0=(d-1)/(2d),
    #     (p)_i/i! <= (i+p-1)^(p-1)/Gamma(p) <= i^(p-1) (1+(p-1)/K)^(p-1) / Gamma(p)  for i > K,
    #     sum_{i>K} i^(-(d-1)/2) <= K^(-(d-3)/2) * 2/(d-3).
    e0 = Fraction(1, 10)
    kappa = Fraction(2 * n, d)
    g0 = 1 - kappa * e0 * (1 - e0)
    q0 = Fraction(d - 1, 2 * d)
    fact = 1
    for t in range(2, d + 1):
        fact *= t
    A = n * fact * (Fraction(d) / (2 * n * (1 - e0))) ** d
    Glo = gamma_lower(p)
    cp = -(-(p - 1).numerator // (p - 1).denominator)          # ceil(p-1)
    infl = (1 + (p - 1) / K) ** cp                             # >= (1+(p-1)/K)^(p-1)
    # K^(-(d-3)/2): exact if d odd, if d even need a lower bound for sqrt(K): use isqrt
    from math import isqrt
    if (d - 3) % 2 == 0:
        Kpow = Fraction(1, K ** ((d - 3) // 2))
    else:
        s = isqrt(K)                                           # s <= sqrt(K)
        Kpow = Fraction(1, K ** ((d - 4) // 2) * s) if d >= 4 else None
    part1 = A / Glo * infl * Kpow * Fraction(2, d - 3)
    # geometric parts: sum_{i>K} i^p g^i <= (K+1)^ceil(p) g^(K+1) / (1 - (1+1/K)^ceil(p) g)
    cpp = -(-p.numerator // p.denominator)                     # ceil(p)
    part2 = None
    ok = True
    tot2 = Fraction(0)
    for g, w in ((g0, Fraction(n, 2 ** d)), (q0, Fraction(1))):
        rho = (1 + Fraction(1, K)) ** cpp * g
        if rho >= 1:
            ok = False
            break
        # g^(K+1) can be a huge fraction, bound it above by a dyadic rational
        gk = IV.frac(g) ** (K + 1)
        gk_up = Fraction(gk.hi, ONE)
        tot2 += w * Fraction((K + 1) ** cpp) * gk_up / (1 - rho)
    if ok:
        part2 = tot2 / Glo * infl
        cands["vertex"] = part1 + part2
    best = min(cands.values())
    return best, cands
