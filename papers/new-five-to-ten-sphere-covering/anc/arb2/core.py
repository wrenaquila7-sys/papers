# core.py - moments of regular Gaussian weights, from one-dimensional integrals (no recursion on the dimension)
#
#   M_0(p) = int over the positive orthant of R^n of  xi^p exp(-(m|xi|^2 + a S^2)/2),   S = sum xi_i,
#   M_1(p) = the same integral over the union of the n orthants with exactly one negative coordinate,
#   M_1^abs(p) = the same with |xi^p|.
#
# For a >= 0:  exp(-a S^2/2) = E exp(i sqrt(a) Z S), Z standard normal, so M_0(p) = E prod_i g_{p_i}(sqrt(a) Z),
#   g_k(u) = int_0^oo x^k exp(-m x^2/2 + i u x) dx.   A negative coordinate contributes int_{-oo}^0 = (-1)^k g_k(-u).
# For a < 0 the same with sqrt(a) = -i sqrt|a| (real integrands).
#
# The mean over Z is a trapezoidal sum with step h over |z| <= Z0.  Errors (derived here, not taken from a library):
#   discretisation: Poisson summation; if int |F(x+iy)| dx <= B for |y| <= b then |T_h - I| <= 2B/(exp(2 pi b/h) - 1);
#   truncation:     |F(z)| <= phi(z) prod g_{p_i}(0) for a >= 0.
# Only scalar ball operations + - * / sqrt exp pi of Arb are used (python-flint arb/acb); no series, polynomial, matrix, FFT or
# special-function routine.  g_0 for real u is  sqrt(pi/(2m)) exp(-y^2) + i sqrt(2/m) Daw(y), y = u/sqrt(2m), with Dawson's function
# from its positive series  Daw(y) = exp(-y^2) y sum_j y^(2j)/(j!(2j+1)),  tail bounded by a geometric series.
import math
from flint import arb, acb, ctx, fmpq, fmpz

ctx.prec = 192
UNIT = arb(0, 1)            # the ball [-1, 1]
PI = arb.pi()


def q2a(x):
    """exact rational -> ball"""
    if isinstance(x, fmpq):
        return arb(x)
    if isinstance(x, int):
        return arb(x)
    if hasattr(x, "numerator"):
        return arb(fmpq(int(x.numerator), int(x.denominator)))
    raise TypeError(type(x))


def sgn(x):
    return (x > 0) - (x < 0)


PAT0 = [()]
PAT2 = [(1, 1)]
PAT4 = [(2, 2), (2, 1, 1), (1, 1, 1, 1)]
PAT6 = [(3, 3), (3, 2, 1), (2, 2, 2), (3, 1, 1, 1), (2, 2, 1, 1), (2, 1, 1, 1, 1), (1,) * 6]
PAT8 = [(4, 4), (4, 3, 1), (4, 2, 2), (4, 2, 1, 1), (4, 1, 1, 1, 1), (3, 3, 2), (3, 3, 1, 1), (3, 2, 2, 1), (3, 2, 1, 1, 1),
        (3, 1, 1, 1, 1, 1), (2, 2, 2, 2), (2, 2, 2, 1, 1), (2, 2, 1, 1, 1, 1), (2,) + (1,) * 6, (1,) * 8]


def gamma_half(k):
    """Gamma(k/2) for an integer k >= 1, exactly from Gamma(1/2) = sqrt(pi), Gamma(1) = 1"""
    if k % 2 == 0:
        return arb(math.factorial(k // 2 - 1))
    r = PI.sqrt()
    j = 1
    while j < k:
        r = r * j / 2
        j += 2
    return r


def g_zero(k, m):
    """g_k(0) = int_0^oo x^k exp(-m x^2/2) dx = (1/2)(2/m)^((k+1)/2) Gamma((k+1)/2), m a ball"""
    t = 2 / m
    r = t ** ((k + 1) // 2)
    if (k + 1) % 2:
        r = r * t.sqrt()
    return r * gamma_half(k + 1) / 2


def daw_series(y2):
    """sum_{j>=0} y2^j/(j! (2j+1)) for a ball y2 >= 0, positive terms, geometric tail bound"""
    y2f = float(y2.upper()) if hasattr(y2, "upper") else float(y2)
    s = arb(1)
    t = arb(1)
    j = 0
    jmin = int(2 * y2f) + 2
    while True:
        j += 1
        t = t * y2 / j
        term = t / (2 * j + 1)
        s = s + term
        if j >= jmin and j % 8 == 0:
            # remaining sum_{i>j} <= term * sum_{r>=1} 2^-r = term   (ratio <= y2/(i) <= 1/2 for i > j >= 2 y2)
            if float(term.upper()) <= 2.0 ** (-ctx.prec) * float(s.lower()):
                return s + term.upper() * arb(0.5, 0.5)
            if j > 200000:
                raise ArithmeticError("series too long")


def g_real(u, m, K, c_re, c_im, two_m):
    """[g_0(u), ..., g_K(u)] for a real ball u >= 0; c_re = sqrt(pi/(2m)), c_im = sqrt(2/m)"""
    y2 = u * u / two_m
    e = (-y2).exp()
    y = u / two_m.sqrt()
    g = [acb(c_re * e, c_im * e * y * daw_series(y2))]
    iu = acb(0, u)
    if K >= 1:
        g.append((1 + iu * g[0]) / m)
    for k in range(1, K):
        g.append((iu * g[k] + k * g[k - 1]) / m)
    return g


def g_minus_i(v, m, K):
    """[g_0(-iv), ..., g_K(-iv)], g_k(-iv) = int_0^oo x^k exp(-m x^2/2 + v x) dx, v a real ball of either sign (moderate size).
    g_0 = sqrt(pi/(2m)) e^{y^2} + sqrt(2/m) sum_j 2^j y^(2j+1)/(2j+1)!!, y = v/sqrt(2m)."""
    y = v / (2 * m).sqrt()
    y2 = y * y
    s = arb(1)
    t = arb(1)
    y2f = float(y2.upper())
    j = 0
    while True:
        j += 1
        t = t * 2 * y2 / (2 * j + 1)
        s = s + t
        if j > 2 * y2f + 2 and float(t.upper()) <= 2.0 ** (-ctx.prec):
            s = s + t.upper() * arb(0.5, 0.5) * 2      # ratios 2 y2/(2i+1) <= 1/2 afterwards
            break
    g = [(PI / (2 * m)).sqrt() * y2.exp() + (2 / m).sqrt() * y * s]
    if K >= 1:
        g.append((1 + v * g[0]) / m)
    for k in range(1, K):
        g.append((v * g[k] + k * g[k - 1]) / m)
    return g


_phi_cache = {}


def _phi_nodes(hq, J):
    key = (hq, J, ctx.prec)
    if key not in _phi_cache:
        h = q2a(hq)
        c = 1 / (2 * PI).sqrt()
        _phi_cache[key] = [c * (-(h * j) ** 2 / 2).exp() for j in range(J + 1)]
    return _phi_cache[key]


def _products(n, pats0, pats1, pats1a, g, gh, gha):
    """values of the integrand (without phi) at one node, for the three lists of patterns"""
    lmax = 8
    pw = {}
    lo = max(0, n - lmax - 1)
    pw[lo] = g[0] ** lo if lo else 1 + 0 * g[0]
    for e in range(lo + 1, n + 1):
        pw[e] = pw[e - 1] * g[0]
    cache = {(): None}

    def prod(p):                      # prod of g[k] over the parts of p (None for the empty product)
        if p in cache:
            return cache[p]
        q = prod(p[1:])
        r = g[p[0]] if q is None else g[p[0]] * q
        cache[p] = r
        return r

    out0 = []
    for p in pats0:
        l = len(p)
        if l > n:
            out0.append(None)
            continue
        q = prod(p)
        out0.append(pw[n - l] if q is None else pw[n - l] * q)

    def one(p, gg):
        l = len(p)
        if l > n:
            return None
        tot = 0
        for v in sorted(set(p)):
            i = p.index(v)
            rest = p[:i] + p[i + 1:]
            q = prod(rest)
            tt = pw[n - l] * gg[v] * p.count(v)
            tot = tot + (tt if q is None else tt * q)
        if n - l > 0:
            q = prod(p)
            tt = pw[n - l - 1] * gg[0] * (n - l)
            tot = tot + (tt if q is None else tt * q)
        return tot
    return out0, [one(p, gh) for p in pats1], [one(p, gha) for p in pats1a]


ZDEF = [13.0]


def set_Z(z):
    ZDEF[0] = float(z)


def moments(n, mq, aq, pats0, pats1=(), pats1a=(), hq=None, Z0=None):
    """rigorous enclosures of M_0(p), p in pats0; M_1(p), p in pats1; M_1^abs(p), p in pats1a.  mq > 0, aq exact rationals (fmpq)."""
    mq = fmpq(mq) if not isinstance(mq, fmpq) else mq
    aq = fmpq(aq) if not isinstance(aq, fmpq) else aq
    assert mq > 0 and aq + mq / n > 0
    if Z0 is None:
        Z0 = ZDEF[0]
    m, a = arb(mq), arb(aq)
    K = max([max(p) if p else 0 for p in list(pats0) + list(pats1) + list(pats1a)] + [1])
    mf, af = float(mq.p) / float(mq.q), float(aq.p) / float(aq.q)
    ratio = 0.5 * (1 + n * max(af, 0.0) / mf)
    target = 0.70 * ctx.prec + 12                    # wanted -log of the relative discretisation error (natural log)
    if hq is None:
        # exponent at the best b: -pi^2/(h^2 ratio); take h = 1/int
        hinv = int(math.ceil(math.sqrt((target * 0.62 + 10) * ratio) / math.pi))
        hq = fmpq(1, max(hinv, 6))
    hf = float(hq.p) / float(hq.q)
    h = arb(hq)
    if aq < 0:
        # |g_k(-iv)| <= exp(v^2/(2 tau)) g_k(0; m - tau) for n|a| < tau < m (complete the square in v x <= v^2/(2 tau) + tau x^2/2)
        tauq = mq / 2 if n * (-aq) < mq / 4 else (n * (-aq) + mq) / 2
        ccq = 1 - n * (-aq) / tauq
        assert ccq > 0
        Z0 = Z0 / math.sqrt(float(ccq.p) / float(ccq.q))
    J = int(math.ceil(Z0 / hf))
    phi = _phi_nodes(hq, J)
    sums0 = [arb(0)] * len(pats0)
    sums1 = [arb(0)] * len(pats1)
    sums1a = [arb(0)] * len(pats1a)
    Zend = h * J
    g0 = [g_zero(k, m) for k in range(K + 1)]
    if aq >= 0:
        sa = a.sqrt() if aq > 0 else arb(0)
        c_re, c_im, two_m = (PI / (2 * m)).sqrt(), (2 / m).sqrt(), 2 * m
        for j in range(J + 1):
            u = sa * h * j
            g = g_real(u, m, K, c_re, c_im, two_m) if (j > 0 and aq > 0) else [acb(x) for x in g0]
            gha = [x.conjugate() for x in g]
            gh = [x if k % 2 == 0 else -x for k, x in enumerate(gha)]
            o0, o1, o1a = _products(n, pats0, pats1, pats1a, g, gh, gha)
            w = phi[j] * (1 if j == 0 else 2)
            for lst, o in ((sums0, o0), (sums1, o1), (sums1a, o1a)):
                for i, x in enumerate(o):
                    if x is not None:
                        lst[i] = lst[i] + w * x.real
        # discretisation bound: int |F(x+iy)|dx <= exp(y^2/2) prod g_{p_i}(-i sqrt(a) b) for |y| <= b
        bf = math.pi / (hf * ratio)
        b = arb(fmpq(int(bf * 1024), 1024))
        v = sa * b
        gb = [None] * (K + 1)
        gb[0] = 2 * (PI / (2 * m)).sqrt() * (v * v / (2 * m)).exp()
        gb[1] = (1 + v * gb[0]) / m
        for k in range(1, K):
            gb[k + 1] = (v * gb[k] + k * gb[k - 1]) / m
        disc = 2 * (b * b / 2).exp() / ((2 * PI * b / h).exp() - 1)
        trunc = 2 * (-(Zend * Zend) / 2).exp() / ((2 * PI).sqrt() * Zend)
        gt = g0
    else:
        aa = -a
        sa = aa.sqrt()
        for j in range(-J, J + 1):
            v = sa * h * j
            g = g_minus_i(v, m, K)
            gha = g_minus_i(-v, m, K)
            gh = [x if k % 2 == 0 else -x for k, x in enumerate(gha)]
            o0, o1, o1a = _products(n, pats0, pats1, pats1a, g, gh, gha)
            w = phi[abs(j)]
            for lst, o in ((sums0, o0), (sums1, o1), (sums1a, o1a)):
                for i, x in enumerate(o):
                    if x is not None:
                        lst[i] = lst[i] + w * x
        tau = arb(tauq)
        cc = arb(ccq)
        gt = [g_zero(k, m - tau) for k in range(K + 1)]
        b = arb(4)
        gb = gt
        disc = 2 * (b * b / 2).exp() / cc.sqrt() / ((2 * PI * b / h).exp() - 1)
        trunc = 2 * (-(cc * Zend * Zend) / 2).exp() / ((2 * PI).sqrt() * cc * Zend)

    def fin(lst, pats, fac):
        res = []
        for s, p in zip(lst, pats):
            l = len(p)
            if l > n:
                res.append(arb(0))
                continue
            pb = gb[0] ** (n - l)
            pt = gt[0] ** (n - l)
            for k in p:
                pb = pb * gb[k]
                pt = pt * gt[k]
            err = fac * (disc * pb + trunc * pt)
            res.append(h * s + err.upper() * UNIT)
        return res
    return fin(sums0, pats0, 1), fin(sums1, pats1, n), fin(sums1a, pats1a, n)


def dirichlet_moments(n, lam, pats0):
    """m = 0, a = lam > 0:  M_0(p) = prod p_i!/(n+|p|-1)! * (1/2)(2/lam)^((n+|p|)/2) Gamma((n+|p|)/2)"""
    res = []
    for p in pats0:
        d = n + sum(p)
        num = 1
        for k in p:
            num *= math.factorial(k)
        t = 2 / lam
        r = t ** (d // 2)
        if d % 2:
            r = r * t.sqrt()
        res.append(arb(fmpq(num, math.factorial(d - 1))) * r * gamma_half(d) / 2 if len(p) <= n else arb(0))
    return res
