"""Rational interval checks for the paper
"Improving the simplex bound for ball coverings in dimensions four to twenty" (W. Aquila, December 2026).

Run with  python3 -I -B anc/verify.py  from the source directory, or  python3 -I -B verify.py  in this directory.
Standard library only, no input files, a few seconds.

Standard output is a CSV table (d, quantity, lower, upper), every bound rounded outwards. It reproduces bounds.csv.
A quantity whose name ends in _lower is a certified lower bound: the two columns bracket the certificate, and the
true value can be larger. Standard error carries one PASS line per dimension, the controls and the scalar checks
for d >= 21. Every decimal on standard error is rounded in the direction that keeps the printed statement true.

What is checked. For 4 <= d <= 20: the entries of Table 1, the hypotheses of Proposition 2 (rounding) and
Proposition 5 (closing) with the constants of Table 1, and the decimals of Theorem 1, Section 6 and the remarks
that are repeated below in PRINTED, in examples and in packing_comparison. For d >= 21: the scalar facts of
Proposition 6, of which the finite ones are checked here and the monotonicity in d is proved in the paper. Also
the scalar facts of Lemma 5. The script does not read the TeX source. Statements that the paper marks as
floating-point computations are not checked here.
"""
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

if not __debug__:
    raise SystemExit("Run without -O or -OO. All assertions must be active.")


class Refused(AssertionError):
    """A hypothesis of the method fails. The reason is a fixed string, so that a control can ask for it."""

    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


def require(condition, reason):
    if not condition:
        raise Refused(reason)


def refused_with(reasons, function, *args):
    """Call function(*args), which must raise Refused with one of the given reasons. Return that reason."""
    try:
        function(*args)
    except Refused as exc:
        assert exc.reason in reasons, ("refused for an unexpected reason", exc.reason)
        return exc.reason
    raise AssertionError("a control that must be refused was accepted")


SQRT_DEN = 10 ** 90          # square roots are enclosed on this grid
COARSE_DEN = 10 ** 120       # long sums are rounded outwards to this grid
ATAN_TERMS = 46              # Machin, even: lower partial sum, error below 5^(-93)
TAYLOR_K = 240               # Taylor terms for E_0[(1+X)^(-d/2)], must be even
SERIES_N = 40                # terms of the binomial series in (1 + x), |x| <= 1/100


# ----------------------------------------------------------------------
# Rational interval arithmetic
# ----------------------------------------------------------------------

def _sqrt_lo(x):
    assert x >= 0
    m = (F(x) * SQRT_DEN ** 2).__floor__()
    root = F(isqrt(m), SQRT_DEN)
    assert root ** 2 <= x
    return root


def _sqrt_hi(x):
    assert x >= 0
    m = -((-F(x) * SQRT_DEN ** 2).__floor__())
    root = F(isqrt(m) + 1, SQRT_DEN)
    assert root ** 2 >= x
    return root


class Interval:
    """Closed rational interval [lo, hi]."""

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert type(lo) in (int, F) and type(hi) in (int, F)
        self.lo, self.hi = F(lo), F(hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        other = interval(other)
        values = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lo > 0 or other.hi < 0, "division by an interval containing zero"
        return self * Interval(min(1 / other.lo, 1 / other.hi), max(1 / other.lo, 1 / other.hi))

    def __rtruediv__(self, other):
        return interval(other) / self

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        if n == 0:
            return Interval(1)
        if self.lo >= 0 or n % 2 == 1:
            return Interval(self.lo ** n, self.hi ** n)
        bound = max(abs(self.lo), abs(self.hi))
        inner = 0 if self.lo <= 0 <= self.hi else min(abs(self.lo), abs(self.hi))
        return Interval(inner ** n, bound ** n)

    def sqrt(self):
        assert self.lo >= 0
        return Interval(_sqrt_lo(self.lo), _sqrt_hi(self.hi))

    def contains(self, x):
        return self.lo <= x <= self.hi

    def width(self):
        return self.hi - self.lo

    def __repr__(self):
        return "[%.17g, %.17g]" % (float(self.lo), float(self.hi))


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def coarsen(x, den=COARSE_DEN):
    """Round an interval outwards to the grid of step 1/den."""
    x = interval(x)
    lo = (x.lo * den).__floor__()
    hi = -((-x.hi * den).__floor__())
    out = Interval(F(lo, den), F(hi, den))
    assert out.lo <= x.lo <= x.hi <= out.hi
    return out


def atan(x):
    """Arctangent on [0, 1) by the alternating series at the endpoints."""
    x = interval(x)
    assert 0 <= x.lo <= x.hi < 1
    assert ATAN_TERMS % 2 == 0, "an even number of terms gives the lower bound"

    def series(t, n):
        return sum((-1) ** j * t ** (2 * j + 1) / (2 * j + 1) for j in range(n))

    return Interval(series(x.lo, ATAN_TERMS), series(x.hi, ATAN_TERMS + 1))


def pi_value():
    return coarsen(16 * atan(Interval(F(1, 5))) - 4 * atan(Interval(F(1, 239))))


def half_power(x, n2):
    """x^(n2/2) for an interval x > 0 and an integer n2 (possibly negative)."""
    x = interval(x)
    assert x.lo > 0
    m, odd = divmod(abs(n2), 2)
    out = x ** m
    if odd:
        out = out * x.sqrt()
    return out if n2 >= 0 else 1 / out


# ----------------------------------------------------------------------
# Output
# ----------------------------------------------------------------------

def _sci(x, up, digits=20):
    """A decimal string with the given number of significant digits, rounded down (up=False) or up (up=True)."""
    x = F(x)
    if x == 0:
        return "0"
    sign = -1 if x < 0 else 1
    ax = abs(x)
    e = len(str(ax.numerator)) - len(str(ax.denominator))
    while F(10) ** e > ax:
        e -= 1
    while F(10) ** (e + 1) <= ax:
        e += 1
    scale = F(10) ** (digits - 1 - e)
    toward_up = up if sign > 0 else not up
    m = (ax * scale).__floor__() if not toward_up else -((-ax * scale).__floor__())
    assert (F(m) / scale <= ax) if not toward_up else (F(m) / scale >= ax)
    s = str(m)
    mant = s[0] + "." + s[1:]
    return ("-" if sign < 0 else "") + mant + "e" + str(e + (len(s) - digits))


def report(d, name, x):
    x = interval(x)
    print(d, name, _sci(x.lo, False), _sci(x.hi, True), sep=",")


def printed_floor(x, digits):
    """Prove that rounding x down to the printed number of decimal places gives the printed value."""
    unit = F(1, 10 ** len(digits.split(".")[1]))
    assert F(digits) <= x.lo <= x.hi < F(digits) + unit, (digits, x)


# ----------------------------------------------------------------------
# Exact moments over lam uniform on the standard simplex in R^n
#   E[prod_s lam_s^e_s X^j] = (n-1)! j! [t^j](prod_s h_{e_s} h_0^(n-|S|)) / (n-1+|e|+2j)!,
#   X = sum lam_i^2, h_e(t) = sum_k (e+2k)!/k! t^k.
# ----------------------------------------------------------------------

def series_h(e, K):
    return [factorial(e + 2 * k) // factorial(k) for k in range(K + 1)]


def series_mul(A, B, K):
    C = [0] * (K + 1)
    for i, a in enumerate(A[:K + 1]):
        if a:
            for j in range(K + 1 - i):
                C[i + j] += a * B[j]
    return C


@lru_cache(maxsize=None)
def series_h0_power(m, K):
    out = [1] + [0] * K
    h0 = series_h(0, K)
    for _ in range(m):
        out = series_mul(out, h0, K)
    return tuple(out)


def monomial_moments(n, exps, K):
    """[E lam^exps X^j for j = 0..K], exps the exponents of |exps| marked coordinates."""
    ser = list(series_h0_power(n - len(exps), K))
    for e in exps:
        ser = series_mul(ser, series_h(e, K), K)
    tot = sum(exps)
    return [F(factorial(n - 1) * factorial(j) * ser[j], factorial(n - 1 + tot + 2 * j)) for j in range(K + 1)]


def central_moments_X(n, K):
    """Exact central moments E[(X - x0)^k], k = 0..K, x0 = E X = 2/(n+1), by integer arithmetic."""
    c = series_h0_power(n, K)
    D = factorial(n - 1 + 2 * K)
    N = [factorial(n - 1) * factorial(j) * c[j] * (D // factorial(n - 1 + 2 * j)) for j in range(K + 1)]
    out = []
    for k in range(K + 1):
        M = sum(comb(k, j) * N[j] * (-2) ** (k - j) * (n + 1) ** j for j in range(k + 1))
        out.append(F(M, D * (n + 1) ** k))
    assert out[0] == 1 and out[1] == 0
    return F(2, n + 1), out


def rising(x, k):
    out = F(1)
    for j in range(k):
        out *= x + j
    return out


# ----------------------------------------------------------------------
# E_0[(1 + X)^(-d/2)], the vertex angle P_d, the count L_d and the simplex bound d_*(d)
#   P_d = sqrt(d+1) Gamma(d/2) / (2 pi^(d/2) (d-1)!) * E_0[(1+X)^(-d/2)]      (radial projection)
#   d_*(d) = (d+1) (d/(d+1))^(d/2) * E_0[(1+X)^(-d/2)]
# ----------------------------------------------------------------------

def taylor_expectation(n, c, s2, K=TAYLOR_K):
    """Enclosure of E_0[((1-c) X + c)^(-s2/2)] for lam uniform on the simplex in R^n, 0 < c < 1.

    Taylor expansion of y^(-s) (s = s2/2) at y0 = (1-c) x0 + c in powers of (1-c)(X - x0), with exact central moments.
    For K even the remainder is nonnegative and at most rising(s, K)/K! * ymin^(-s-K) (1-c)^K E(X - x0)^K,
    ymin = (1-c)/n + c the least value of (1-c) X + c (X >= 1/n).
    """
    assert K % 2 == 0 and 0 < c < 1
    x0, mu = central_moments_X(n, K)
    s = F(s2, 2)
    y0 = (1 - c) * x0 + c
    total = F(0)
    for k in range(K):
        total += (-1) ** k * rising(s, k) / factorial(k) * ((1 - c) / y0) ** k * mu[k]
    ymin = (1 - c) / n + c
    # remainder bound: rising(s,K)/K! * ymin^(-s-K) * (1-c)^K * mu_K, and ymin^(-s) <= ymin^(-ceil(s)) since ymin < 1
    rem = rising(s, K) / factorial(K) * ymin ** (-(s2 + 1) // 2 - K) * (1 - c) ** K * mu[K]
    assert mu[K] >= 0 and rem >= 0
    lead = half_power(Interval(y0), -s2)            # y0^(-s)
    return coarsen(lead * Interval(total)) + Interval(0, rem), rem


def gamma_half(n2):
    """Gamma(n2/2) for an integer n2 >= 1, as (rational, power of sqrt(pi)) with Gamma = rational * pi^(odd/2)."""
    if n2 % 2 == 0:
        return F(factorial(n2 // 2 - 1)), 0
    m = (n2 - 1) // 2                                # Gamma(m + 1/2) = (2m)! / (4^m m!) sqrt(pi)
    return F(factorial(2 * m), 4 ** m * factorial(m)), 1


def cone_fraction(n, c, pi, E=None):
    """Solid-angle fraction of a cone in R^n generated by n unit vectors with all pairwise products c.

    = sqrt(det G) Gamma(n/2) / (2 pi^(n/2) (n-1)!) * E_0[((1-c)X + c)^(-n/2)], det G = (1-c)^(n-1) (1+(n-1)c).
    """
    if n == 1:
        return Interval(F(1, 2))
    if E is None:
        E, _ = taylor_expectation(n, c, n)
    g_rat, g_sqrtpi = gamma_half(n)
    detG = Interval((1 - c) ** (n - 1) * (1 + (n - 1) * c))
    # pi^(n/2) / sqrt(pi)^g_sqrtpi = pi^((n - g_sqrtpi)/2), an integer power of pi
    pipow = pi ** ((n - g_sqrtpi) // 2)
    return coarsen(detG.sqrt() * g_rat * E / (2 * pipow * factorial(n - 1)))


# ----------------------------------------------------------------------
# The rounding constants
# ----------------------------------------------------------------------

def binom_series(gamma, x, start, N=SERIES_N):
    """sum_{n >= start} binom(gamma, n) x^n for an interval x with |x| <= 1/2, with a rigorous tail.

    Valid when |binom(gamma, n)| is nonincreasing for n >= start (true below, checked), so the tail after N
    terms is at most |binom(gamma, start)| |x|^(N+1) / (1 - |x|).
    """
    x = interval(x)
    ax = max(abs(x.lo), abs(x.hi))
    assert ax <= F(1, 2)
    coeffs = []
    b = F(1)
    for n in range(N + 1):
        if n > 0:
            b = b * (gamma - (n - 1)) / n
        coeffs.append(b)
    for n in range(start, N):
        assert abs(coeffs[n + 1]) <= abs(coeffs[n])
    total = Interval(0)
    for n in range(N, start - 1, -1):
        total = total * x + coeffs[n]
    for _ in range(start):
        total = total * x
    tail = abs(coeffs[start]) * ax ** (N + 1) / (1 - ax)
    return coarsen(total + Interval(-tail, tail))


def phi_shift(d, x):
    """phi(1 + x) = 1 - p(1+x) + (d/2)(1+x)^(1+2/d) = (d/2) sum_{n>=2} binom(1+2/d, n) x^n (cancellation free)."""
    return F(d, 2) * binom_series(1 + F(2, d), x, 2)


def root_shift(d, x):
    """(1 + x)^(2/d) - 1 = sum_{n>=1} binom(2/d, n) x^n."""
    return binom_series(F(2, d), x, 1)


def method_constants(d, P, pi):
    """L, k, eps_a = 1 - a, eps_b = b - 1, q - 1, r - 1, alpha, beta, the gaps and the relative gain."""
    p = F(d + 2, 2)
    L = 1 / P
    k = L.lo.__floor__()
    require(k == L.hi.__floor__(), "the integer part of L is not determined")
    require(k < L.lo and L.hi < k + 1, "L is not strictly between consecutive integers")
    eps_a = coarsen(1 - k * P)                       # 1 - a, a = k/L
    eps_b = coarsen((k + 1) * P - 1)                 # b - 1, b = (k+1)/L
    assert eps_a.lo > 0 and eps_b.lo > 0
    phi_a, phi_b = phi_shift(d, -eps_a), phi_shift(d, eps_b)
    qm1, rm1 = root_shift(d, -eps_a), root_shift(d, eps_b)
    assert qm1.hi < 0 < rm1.lo
    alpha = coarsen((phi_b - phi_a) / P)             # b - a = 1/L = P
    beta = coarsen(phi_a + alpha * eps_a)            # G(1) = phi(a) + alpha (1 - a)
    assert beta.lo > 0, "no gain"
    assert beta.hi < 1 + alpha.lo
    gap_q = coarsen(alpha - p * qm1)
    gap_r = coarsen(p * rm1 - alpha)
    assert gap_q.lo > 0 and gap_r.lo > 0
    gain = coarsen(beta / (1 + alpha - beta))        # d_*/(1 - beta/(1+alpha)) = d_* (1 + gain)
    return dict(L=L, k=k, eps_a=eps_a, eps_b=eps_b, phi_a=phi_a, phi_b=phi_b, qm1=qm1, rm1=rm1,
                alpha=alpha, beta=beta, gap_q=gap_q, gap_r=gap_r, gain=gain)


def D_ratio(d, t, x):
    """D(t, x)/(x - t)^2, D(t, x) = t^p x^(-d/2) - p t + (d/2) x, p = (d+2)/2, for intervals 0 < t < x."""
    t, x = interval(t), interval(x)
    assert t.lo > 0 and x.lo > t.hi
    D = half_power(t, d + 2) * half_power(x, -d) - F(d + 2, 2) * t + F(d, 2) * x
    return D / (x - t) ** 2


def J_const(d, xmax, qm1, rm1, step=F(1, 10000)):
    """A lower bound for J(xmax) = min over t in [q, r] of D(t, xmax)/(xmax - t)^2 (cells of width <= step)."""
    lo, hi = 1 + qm1.lo, 1 + rm1.hi
    cells = max(1, -((-(hi - lo) / step).__floor__()))
    best = None
    for j in range(cells):
        t = Interval(lo + (hi - lo) * F(j, cells), lo + (hi - lo) * F(j + 1, cells))
        value = D_ratio(d, t, xmax).lo
        best = value if best is None else min(best, value)
    assert best > 0
    return best


def J_upper(d, xmax, qm1):
    """An upper bound for J(xmax): the quotient D(t, xmax)/(xmax - t)^2 at t = q, a point of [q, r].

    By the proof of Proposition 3 the quotient does not increase in x, so J(x) <= J(x') whenever x' <= x.
    """
    q = Interval(1 + qm1.lo, 1 + qm1.hi)
    return D_ratio(d, q, xmax).hi


# ----------------------------------------------------------------------
# The variance constant: Jensen lower bounds for kappa_V and kappa_W
#   At a corner i the cone is parametrised by lam on the simplex over the other d vertices, l_m = lam_m - [m = i],
#   U = ((d+1)/d)(1 + X) and p_m.h = ((d+1)/d) l_m. With at the reduced form of h^T B h and Ut = 1 + X:
#   kappa_V = (2 Var_A + (d-1) Var_B) / (2(d-1)),  kappa_W = (4 Var_A + (d-3) Var_B) / (2(d+1)),
#   Var = Var(at/Ut) under the cone measure, >= EN^(k+1) / (2 ENX^k E_0[Ut^(-d/2)]^2), k = d/2 + 2 (Jensen).
# ----------------------------------------------------------------------

def pmul(A, B):
    C = {}
    for ka, ca in A.items():
        for kb, cb in B.items():
            key = tuple(x + y for x, y in zip(ka, kb))
            C[key] = C.get(key, 0) + ca * cb
    return {k: v for k, v in C.items() if v != 0}


def padd(A, B, sign=1):
    C = dict(A)
    for k, v in B.items():
        C[k] = C.get(k, 0) + sign * v
    return {k: v for k, v in C.items() if v != 0}


def var(n, j):
    e = [0] * n
    e[j] = 1
    return {tuple(e): F(1)}


def const(n, c):
    return {tuple([0] * n): F(c)}


def corner_polynomials(d):
    """The reduced forms at in the marked coordinates, and the number of corners of each type."""
    V_A = padd(const(1, 1), pmul(var(1, 0), var(1, 0)), -1)                   # 1 - l1^2            (marked: l1)
    V_B = padd(pmul(var(2, 0), var(2, 0)), pmul(var(2, 1), var(2, 1)), -1)    # l0^2 - l1^2         (l0, l1)
    W_A = pmul(padd(const(3, -1), var(3, 2), -1), padd(var(3, 0), var(3, 1), -1))  # -(1+l3)(l1-l2) (l1, l2, l3)
    W_B = pmul(padd(var(4, 0), var(4, 3), -1), padd(var(4, 1), var(4, 2), -1))     # (l0-l3)(l1-l2) (l0..l3)
    return {"V_A": (V_A, 2), "V_B": (V_B, d - 1), "W_A": (W_A, 4), "W_B": (W_B, d - 3)}


def poly_moments(d, poly, K):
    out = [F(0)] * (K + 1)
    for exps, c in poly.items():
        m = monomial_moments(d, exps, K)
        for j in range(K + 1):
            out[j] += c * m[j]
    return out


def weighted_expectation(n, poly, s2, K=60):
    """Enclosure of E_0[g (1 + X)^(-s2/2)] for a polynomial g in the marked coordinates with g >= 0 on the simplex.

    Lemma 4 with the weight g and c = 1/2: write 1 + X = 2Y and expand Y^(-s), s = s2/2, at y0 = (1 + x0)/2 in
    powers of (X - x0)/2. For K even the remainder lies between 0 and
    rising(s, K)/K! * ymin^(-s-K) 2^(-K) E_0[g (X - x0)^K], because g >= 0. Used only in the controls.
    """
    assert K % 2 == 0
    mom = poly_moments(n, poly, K)                               # E_0[g X^j], j = 0..K
    x0 = F(2, n + 1)
    central = [sum(comb(m, j) * (-x0) ** (m - j) * mom[j] for j in range(m + 1)) for m in range(K + 1)]
    assert central[K] >= 0
    s = F(s2, 2)
    y0 = (1 + x0) / 2
    total = sum((-1) ** m * rising(s, m) / factorial(m) * (F(1, 2) / y0) ** m * central[m] for m in range(K))
    ymin = (F(1, n) + 1) / 2
    rem = rising(s, K) / factorial(K) * ymin ** (-(s2 + 1) // 2 - K) * F(1, 2) ** K * central[K]
    assert rem >= 0
    lead = half_power(Interval(y0), -s2)                         # y0^(-s)
    return coarsen((coarsen(lead * Interval(total)) + Interval(0, rem)) / half_power(Interval(2), s2))


def jensen_term(d, poly, E0):
    """EN^(k+1) / (2 ENX^k E0^2), k = d/2 + 2, with EN, ENX the exact moments of the Jensen step."""
    nm = len(next(iter(poly)))
    one = const(nm, 1)
    a2 = pmul(poly, poly)
    m_a2, m_a, m_1 = poly_moments(d, a2, 3), poly_moments(d, poly, 3), poly_moments(d, one, 3)

    def E(m, j):                      # E[g (1 + X)^j]
        return sum(comb(j, i) * m[i] for i in range(j + 1))

    EN = 2 * E(m_a2, 0) * E(m_1, 2) - 2 * E(m_a, 1) ** 2
    ENX = 2 * E(m_a2, 1) * E(m_1, 3) - 2 * E(m_a, 2) ** 2
    assert EN > 0 and ENX > 0
    ratio = Interval(EN / ENX)
    if d % 2 == 0:
        term = EN * ratio ** (d // 2 + 2)
    else:
        term = EN * ratio ** ((d + 3) // 2) * ratio.sqrt()       # (EN/ENX)^(d/2 + 2)
    return coarsen(term / (2 * E0 ** 2)), EN, ENX


def kappa_bounds(d, E0):
    terms = {}
    for name, (poly, copies) in corner_polynomials(d).items():
        # a corner type that does not occur (d - 3 = 0 corners in dimension three) contributes nothing
        terms[name] = jensen_term(d, poly, E0)[0] if copies > 0 else Interval(0)
    kV = (2 * terms["V_A"] + (d - 1) * terms["V_B"]) / (2 * (d - 1))
    kW = (4 * terms["W_A"] + (d - 3) * terms["W_B"]) / (2 * (d + 1))
    return coarsen(kV), coarsen(kW)


def p1_mul(A, B):
    C = [F(0)] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            C[i + j] += a * b
    return C


def p1_add(A, B, sb=1):
    n = max(len(A), len(B))
    return [(A[i] if i < len(A) else F(0)) + sb * (B[i] if i < len(B) else F(0)) for i in range(n)]


# ----------------------------------------------------------------------
# The determinant inequality  prod(1 + x_j) >= 1 - theta sum x_j^2  (x_j >= -1, sum x_j = 0)
#   theta = 36/25 in every dimension and theta = 3/4 for d = 4 (Lemma 5 of the paper).
# ----------------------------------------------------------------------

def log_bound(x, terms=200):
    """An enclosure of log(x) for rational x > 0 by log x = 2 atanh((x-1)/(x+1)), alternating-free positive series."""
    z = F(x - 1, 1) / (x + 1)
    az = abs(z)
    assert az < 1
    total = sum(az ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = az ** (2 * terms + 1) / ((2 * terms + 1) * (1 - az ** 2))
    out = Interval(2 * total, 2 * (total + tail))
    return out if z >= 0 else -out


def determinant_lemma_checks(d):
    """The scalar facts behind Lemma 5, and a control: no constant below (d-1)/d holds at the boundary point."""
    # (i) psi(-5/6) = (36/25)(ln 6 - 5/6) <= 36/25, i.e. ln 6 <= 11/6
    ln6 = log_bound(F(6))
    assert ln6.hi < F(11, 6)
    # the boundary point x = (-1, 1/(d-1), ..., 1/(d-1)): prod = 0, sum x^2 = d/(d-1)
    s2 = 1 + F(d - 1, (d - 1) ** 2)
    assert 0 >= 1 - F(36, 25) * s2, "theta = 36/25 must hold at the boundary point"
    assert 0 == 1 - F(d - 1, d) * s2                      # equality at this point with the constant (d-1)/d
    fails = 0 < 1 - F(7, 10) * F(d - 1, d) * s2            # control: a smaller constant fails there
    # (ii) d = 4: the two-value families factor as stated in the paper
    if d == 4:
        u = [F(0), F(1)]
        # (u,u,u,4-3u): u^3 (4-3u) + (3/4)(3u^2 + (4-3u)^2) - 4 = (u-1)^2 (4-3u)(2+u)
        lhs = p1_add(p1_add(p1_mul([F(0), F(0), F(0), F(1)], [F(4), F(-3)]),
                            [F(3, 4) * c for c in p1_add([F(0), F(0), F(3)], p1_mul([F(4), F(-3)], [F(4), F(-3)]))]),
                     [F(4)], -1)
        rhs = p1_mul(p1_mul([F(-1), F(1)], [F(-1), F(1)]), p1_mul([F(4), F(-3)], [F(2), F(1)]))
        assert p1_add(lhs, rhs, -1) == [F(0)] * len(lhs)
        # (u,u,2-u,2-u), z = u(2-u): z^2 + (3/4)(8 - 4z) - 4 = (z-1)(z-2)
        z2 = p1_add(p1_add([F(0), F(0), F(1)], [F(6), F(-3)]), [F(4)], -1)
        assert z2 == p1_mul([F(-1), F(1)], [F(-2), F(1)])
        # and 2u^2 + 2(2-u)^2 = 8 - 4u(2-u)
        assert p1_add([F(0), F(0), F(2)], [2 * c for c in p1_mul([F(2), F(-1)], [F(2), F(-1)])]) == \
            p1_add([F(8)], [-4 * c for c in p1_mul([F(0), F(1)], [F(2), F(-1)])])
    return fails


# ----------------------------------------------------------------------
# The stated constants of the paper (Table 1)
# ----------------------------------------------------------------------

DIMS = list(range(4, 21))

def two_digits_down(x):
    """The largest number m 10^e <= x with m a two-digit integer."""
    x = F(x)
    assert x > 0
    e = 0
    while x * F(10) ** e < 10:
        e += 1
    while x * F(10) ** e >= 100:
        e -= 1
    return F((x * F(10) ** e).__floor__(), 1) / F(10) ** e


def two_digits_up(x):
    x = F(x)
    assert x > 0
    e = 0
    while x * F(10) ** e < 10:
        e += 1
    while x * F(10) ** e >= 100:
        e -= 1
    return F(-((-x * F(10) ** e).__floor__()), 1) / F(10) ** e


def theta_of(d):
    return F(3, 4) if d == 4 else F(36, 25)


def lemma_check(d, c, E0, K1, C, tau):
    """The hypotheses of Propositions 2 and 5 for these constants. Returns the certificates, or raises Refused."""
    theta = theta_of(d)
    Jd = J_const(d, Interval(d), c["qm1"], c["rm1"])
    out = dict(J_d=Jd)
    require(max(c["gap_q"].hi, c["gap_r"].hi) < C, "C is not proved to exceed both gaps")
    require(C <= F(3, 8), "C exceeds 3/8")
    if tau < d * (d - 1):
        out["case1"] = Jd * K1 * tau
        require(out["case1"] >= C, "the first condition of Proposition 5 is not proved")
        xt = 1 + (Interval(F(d - 1, d) * tau)).sqrt()
        assert xt.hi < d
        assert xt.lo > 1 + c["rm1"].hi
        Jt = J_const(d, Interval(xt.hi), c["qm1"], c["rm1"])
        out["x_tau"] = xt
    else:
        assert tau == d * (d - 1), "tau must be at most d(d-1)"
        Jt = Jd                                          # x_tau = d
    out["J_tau"] = Jt
    out["case2"] = Jt * K1                                # must be at least (4/3) theta C
    out["case2_needed"] = F(4, 3) * theta * C
    require(out["case2"] >= out["case2_needed"], "the second condition of Proposition 5 is not proved")
    return out


# The constants of Table 1 and Section 6: d -> (K_1, C, tau, gamma), gamma a lower bound for the relative gain.
STATED = {
    4: (F("0.011"), F("0.0074"), F("1.3"), F("1.1e-5")),
    5: (F("0.0058"), F("0.0014"), F(20), F("5.2e-7")),
    6: (F("0.0034"), F("0.00023"), F(30), F("1.1e-8")),
    7: (F("0.0021"), F("3.6e-5"), F(42), F("4.9e-10")),
    8: (F("0.0014"), F("5.3e-6"), F(56), F("5.3e-12")),
    9: (F("0.00099"), F("7.3e-7"), F(72), F("2.1e-13")),
    10: (F("0.00071"), F("9.5e-8"), F(90), F("1.2e-15")),
    11: (F("0.00053"), F("1.2e-8"), F(110), F("3.3e-17")),
    12: (F("0.00040"), F("1.5e-9"), F(132), F("8.3e-19")),
    13: (F("0.00030"), F("1.7e-10"), F(156), F("7.6e-21")),
    14: (F("0.00024"), F("1.8e-11"), F(182), F("1.1e-22")),
    15: (F("0.00019"), F("2.0e-12"), F(210), F("1.1e-24")),
    16: (F("0.00015"), F("2.0e-13"), F(240), F("1.6e-26")),
    17: (F("0.00012"), F("2.0e-14"), F(272), F("4.0e-29")),
    18: (F("0.00010"), F("1.9e-15"), F(306), F("1.6e-30")),
    19: (F("0.000087"), F("1.8e-16"), F(342), F("1.4e-32")),
    20: (F("0.000073"), F("1.7e-17"), F(380), F("1.2e-34")),
}


# The truncated decimals printed in Table 1: d -> (floor of L_d, fractional part of L_d, d_*(d)).
PRINTED = {
    4: (102, "0.2004", "1.6584140414"),
    5: (520, "0.2795", "1.8852350064"),
    6: (2935, "0.1754", "2.1120561175"),
    7: (18047, "0.4943", "2.3386600758"),
    8: (119490, "0.8576", "2.5649875366"),
    9: (844124, "0.4778", "2.7910363446"),
    10: (6317044, "0.9099", "3.0168248908"),
    11: (49790957, "0.8303", "3.2423778138"),
    12: (411394692, "0.4143", "3.4677202778"),
    13: (3549118951, "0.2120", "3.6928757601"),
    14: (31862546869, "0.2804", "3.9178653234"),
    15: (296817752223, "0.2415", "4.1427075202"),
    16: (2861977321470, "0.5906", "4.3674185538"),
    17: (28501135169478, "0.0625", "4.5920125289"),
    18: (292578264770526, "0.4511", "4.8165017188"),
    19: (3090745496183799, "0.4521", "5.0408968155"),
    20: (33547603764044641, "0.4774", "5.2652071544"),
}


def examples(results, lemmas):
    """The decimal statements of Theorem 1, Section 6 and the remarks that depend on the enclosures."""
    out = []
    r4, r5, l4, l5 = results[4], results[5], lemmas[4], lemmas[5]
    # Theorem 1: the sharper bounds in dimensions four and five, and the truncated values quoted in Remark 2
    assert (r4["dstar"] * (1 + r4["gain"])).lo > F("1.65843302")
    assert (r5["dstar"] * (1 + r5["gain"])).lo > F("1.88523598")
    printed_floor(r4["dstar"] * (1 + r4["gain"]), "1.6584330")
    printed_floor(r5["dstar"] * (1 + r5["gain"]), "1.8852359")
    out.append("Theorem 1: covering density > 1.65843302 (d = 4) and > 1.88523598 (d = 5)")
    # Section 6: the certificates quoted for d = 4 (tau = 13/10) and d = 5
    assert STATED[4][2] == F(13, 10) and l4["J_d"] > F("0.5624054") and l4["J_tau"] > F("1.2589494")
    assert l4["case1"] > F("0.0080") and l4["case2"] > F("0.0138") and l4["case2_needed"] == STATED[4][1] == F("0.0074")
    assert l5["case2"] > F("0.00326") and l5["case2_needed"] == F("0.002688")
    out.append("Section 6: J(4) > 0.5624054, J(x_tau) > 1.2589494, 0.0080 and 0.0138 against 0.0074 (d = 4), "
               "0.00326 against 0.002688 (d = 5)")
    # Remark 1: the absolute gains, to two significant figures
    for d, text in ((4, "1.9e-5"), (5, "9.8e-7")):
        gain = results[d]["dstar"] * results[d]["gain"]
        half = F(text) / (2 * int(text[0] + text[2]))             # half a unit of the second figure
        assert F(text) - half <= gain.lo and gain.hi < F(text) + half, (d, gain)
    out.append("Remark 1: the absolute gains round to 1.9e-5 (d = 4) and 9.8e-7 (d = 5)")
    return out


def lattice_densities(pi):
    """The covering densities of A_4^* and A_5^* quoted in Remark 1: sqrt(d+1) kappa_d (d(d+2)/(12(d+1)))^(d/2)."""
    kappa4 = pi ** 2 / 2
    kappa5 = 8 * pi ** 2 / 15
    printed_floor(Interval(5).sqrt() * kappa4 * half_power(Interval(F(24, 60)), 4), "1.7655285")
    printed_floor(Interval(6).sqrt() * kappa5 * half_power(Interval(F(35, 72)), 5), "2.1242859")
    return "Remark 1: the covering densities of A_4^* and A_5^* are 1.7655285... and 2.1242859..."


def packing_comparison():
    """The arithmetic of Remark 5: the gain c_0 K_1 eps^3/(8 d^4) of (20) against gamma_d, for 4 <= d <= 20.

    eps is the larger of the two void fractions stated in the two cited preprints: 1/(6e15 d), or 1/(45e10) for
    d = 4, and xi_d/(1 + xi_d) with the stated values of xi_4, xi_5, xi_6. Remark 5 writes xi_d for the bounds that
    the second source states for its kappa_d (in the paper kappa_d is the volume of the unit ball). For d >= 7 that
    source states kappa_d >= xi_d = 1e-21 d^(-2) (log(ed))^(-5), which is below 1e-21 and so below the first value.
    Only this arithmetic is checked. The sketch of the remark and the cited bounds are not.
    """
    kappa = {4: F("1.955805788e-10"), 5: F("6.157491193e-11"), 6: F("2.696412478e-11")}
    for d in DIMS:
        first = F(1, 45 * 10 ** 10) if d == 4 else F(1, 6 * 10 ** 15 * d)
        second = kappa[d] / (1 + kappa[d]) if d in kappa else F(1, 10 ** 21)
        if d not in kappa:
            assert second < first
        eps = max(first, second)
        K1, gamma = STATED[d][0], STATED[d][3]
        c0 = F(d + 2, 8) / half_power(Interval(d), d + 2)          # (d+2)/(8 d^(d/2+1))
        gain = c0 * K1 * eps ** 3 / (8 * d ** 4)
        assert (c0 * K1).hi <= F(1, 2)
        assert gain.hi < F(1, 10 ** 36) and gain.hi * 10 ** 30 < gamma and eps ** 3 * 10 ** 17 < gamma
    return ("Remark 5: for 4 <= d <= 20 and the stated void fractions, the gain (20) is below 1e-36 and below "
            "1e-30 gamma_d, and eps^3 is below 1e-17 gamma_d")


def controls_global(pi, results):
    """Controls. Each one must come out as stated, otherwise the script stops."""
    fired = []
    # (a) d = 2: L_2 = 6 exactly, the simplex bound is sharp in the plane, and the rounding must be refused.
    E2, _ = taylor_expectation(2, F(1, 2), 2)
    P2 = cone_fraction(2, F(1, 2), pi, E=E2)
    assert P2.contains(F(1, 6)) and P2.width() < F(1, 10 ** 30)
    refused_with({"the integer part of L is not determined"}, method_constants, 2, P2, pi)
    refused_with({"L is not strictly between consecutive integers"}, method_constants, 2, Interval(F(1, 6)), pi)
    fired.append("d=2: the enclosure of L_2 contains 6 and is refused, and so is L_2 = 6 itself")
    # (b), (c) the closed forms in dimensions three and four. The two enclosures of each angle must meet, and the
    #     closed form with a relative perturbation of 1e-25 of either sign must be excluded.
    E3h, _ = taylor_expectation(3, F(1, 2), 3)
    P3 = cone_fraction(3, F(1, 2), pi, E=E3h)
    closed3 = atan(Interval(2).sqrt() / 5) / (2 * pi)                # (3 arccos(1/3) - pi)/(4 pi)
    P4 = results[4]["P"]
    closed4 = F(1, 20) - atan(1 / Interval(15).sqrt()) / (2 * pi)    # arccos(1/4)/(2 pi) - 1/5
    for d, P, closed in ((3, P3, closed3), (4, P4, closed4)):
        assert P.lo <= closed.hi and closed.lo <= P.hi, ("the two enclosures of P_d are disjoint", d)
        up, down = closed * (1 + F(1, 10 ** 25)), closed * (1 - F(1, 10 ** 25))
        assert up.lo > P.hi and down.hi < P.lo, ("a perturbed closed form is not excluded", d)
    fired.append("d=3,4: the enclosures of P_d meet the closed forms and exclude them perturbed by 1e-25 either way")
    # (d) Gram's relation sum_k (-1)^k C(d+1,k+1) beta_k = 0 for d = 4, 5, with the internal angles computed in the
    #     same way: the cone at a k-face is generated by m = d - k unit vectors with products 1/(k + 2). For d >= 6
    #     the Taylor remainder bound of some intermediate faces is too wide for this to be a sharp test.
    for d in (4, 5):
        terms = []
        for k in range(d + 1):
            m = d - k
            beta_k = Interval(1) if m == 0 else (results[d]["P"] if m == d else cone_fraction(m, F(1, d - m + 2), pi))
            terms.append((-1) ** k * comb(d + 1, k + 1) * beta_k)
        S = sum(terms[1:], terms[0])
        assert S.contains(0) and S.width() < F(1, 10 ** 20), ("Gram relation", d, S)
        shift = (d + 1) * results[d]["P"] * F(1, 10 ** 15)
        assert not (S + shift).contains(0) and not (S - shift).contains(0), ("Gram relation, spoiled", d)
    fired.append("d=4,5: Gram's relation holds within the enclosures and fails with the vertex angle spoiled by "
                 "1e-15 either way")
    # (e) d = 3: the two conditions of Proposition 5 cannot both hold, whatever tau in (0, 6], whatever constant
    #     K_1 admissible in Proposition 4 (so K_1 <= kappa_V), whatever C above both gaps, and even with
    #     theta = 2/3, the least constant possible in Lemma 5. This needs upper bounds: kappa_V from enclosures of
    #     the two variances, J from its value at t = q, and a lower bound for the larger gap.
    E3 = coarsen(E3h / half_power(Interval(2), 3))                   # E_0[(1 + X)^(-3/2)]
    polys = corner_polynomials(3)
    a_A, a_B = polys["V_A"][0], polys["V_B"][0]                     # 1 - l1^2 and l0^2 - l1^2, two corners each
    second_A = weighted_expectation(3, pmul(a_A, a_A), 7) / E3       # E_mu[(a/U)^2], U = 1 + X
    mean_A = weighted_expectation(3, a_A, 5) / E3                    # E_mu[a/U], where a >= 0
    var_A = second_A - mean_A ** 2
    var_B = weighted_expectation(3, pmul(a_B, a_B), 7) / E3          # the mean vanishes by symmetry
    kappa_V = coarsen((2 * var_A + 2 * var_B) / 4)                   # (2 V_A + (d-1) V_B)/(2(d-1)) at d = 3
    assert kappa_V.lo > 0 and kappa_V.width() < F(1, 10 ** 12)
    assert kappa_bounds(3, E3)[0].hi < kappa_V.lo                    # the Jensen bound lies below it
    c3 = method_constants(3, P3, pi)
    gap = max(c3["gap_q"].lo, c3["gap_r"].lo)
    J3 = J_upper(3, Interval(3), c3["qm1"])
    x1 = 1 + Interval(F(2, 3)).sqrt()                                # x_tau at tau = 1
    J1 = J_upper(3, Interval(x1.lo), c3["qm1"])
    assert J3 * kappa_V.hi < gap                                     # tau <= 1: J(3) K_1 tau < C
    assert J1 * kappa_V.hi < F(8, 9) * gap                           # tau >= 1: J(x_tau) K_1 <= J(x_1) K_1 < (4/3)(2/3) C
    # the decimals printed in Section 6
    assert kappa_V.hi < F("0.0278519") and J3 * kappa_V.hi < F("0.0153")
    assert F(9, 8) * J1 * kappa_V.hi < F("0.0297") and gap > F("0.0368")
    fired.append("d=3: kappa_V < %s, J(3) < %s, J(x_1) < %s, larger gap > %s: the conditions of Proposition 5 "
                 "fail for every tau" % (_sci(kappa_V.hi, True, 6), _sci(J3, True, 6), _sci(J1, True, 6),
                                         _sci(gap, False, 6)))
    # (f) d_*(4) and d_*(5) lie inside two earlier enclosures from an independent quadrature, repeated here.
    earlier = {4: (F("1.658414041426510"), F("1.658414041426511")),
               5: (F("1.885235001546819"), F("1.885235008576589"))}
    for d, (lo, hi) in earlier.items():
        ds = results[d]["dstar"]
        assert lo <= ds.lo and ds.hi <= hi, ("d_* outside the earlier enclosure", d)
    fired.append("d=4,5: d_* lies inside the enclosures of an independent quadrature")
    # (g) d = 4: with theta = 36/25 in place of 3/4 the conditions of Proposition 5 fail for K_1(4) and C_4 of
    #     Table 1 and every tau in (0, 12]. So the four-dimensional case of Lemma 5 is used.
    K1, C, _, _ = STATED[4]
    qm1 = results[4]["qm1"]
    tau0 = F(1196, 1000)
    assert J_upper(4, Interval(4), qm1) * K1 * tau0 < C                       # tau <= tau0: the first condition fails
    x0 = 1 + Interval(F(3, 4) * tau0).sqrt()
    assert J_upper(4, Interval(x0.lo), qm1) * K1 < F(4, 3) * F(36, 25) * C    # tau >= tau0: the second one fails
    fired.append("d=4: with theta = 36/25 the conditions of Proposition 5 fail for the constants of Table 1 and "
                 "every tau")
    return fired


def high_dimensions(pi):
    """The finite scalar facts behind Proposition 6 (every d >= 21 with L_d not an integer).

    u_d = sqrt(d+1) Gamma(d/2) (1+1/d)^(-d/2) / (2 pi^(d/2) (d-1)!) bounds P_d from above, and
    R(d) = 144 d(d+1)(d+2)(d+3) 2^(d/2) u_d must be below 1. The paper proves that u_d decreases and that
    R(d+1)/R(d) <= ((d+4)/d) sqrt((d+2)/(d+1)) / sqrt(pi d) < 1/5 for d >= 21. Here: d = 21, and 21 <= d <= 40.
    """
    out = []
    d = 21
    g_rat, g_sqrtpi = gamma_half(d)
    u = (Interval(d + 1).sqrt() * g_rat * half_power(Interval(F(d, d + 1)), d)
         / (2 * pi ** ((d - g_sqrtpi) // 2) * factorial(d - 1)))
    R = 144 * d * (d + 1) * (d + 2) * (d + 3) * half_power(Interval(2), d) * u
    assert R.hi < F("2.2e-7"), R                               # the bound printed in Section 7
    out.append("R(21) < " + _sci(R.hi, True, 4))
    assert u.hi < F(1, 10 ** 17)
    out.append("u_21 < " + _sci(u.hi, True, 4))
    for dd in range(21, 41):                   # u_{d+1}/u_d <= sqrt((d+2)/(d+1)) sqrt(d/2) / (sqrt(pi) d) < 1
        assert (Interval(F(dd + 2, dd + 1)).sqrt() * Interval(F(dd, 2)).sqrt() / (pi.sqrt() * dd)).hi < 1
    for d in range(21, 41):
        ratio = F(d + 4, d) * Interval(F(d + 2, d + 1)).sqrt() / (pi * d).sqrt()
        assert ratio.hi < F(1, 5)
        assert d > 21 or ratio.hi < F(15, 100)                 # the value quoted in Section 7
        assert 2 * d * d - 7 * d - 32 > 0                      # J(d) >= 2/5
    out.append("R(d+1)/R(d) < 1/5 for 21 <= d <= 40 (and the bound decreases in d)")
    # the two second moments used for K_1 >= 2^(-d/2) / (10 d(d+1)(d+2)(d+3)), checked exactly for 4 <= d <= 40
    polys = corner_polynomials(40)
    for d in range(4, 41):
        q = d * (d + 1) * (d + 2) * (d + 3)
        aV = pmul(polys["V_B"][0], polys["V_B"][0])
        aW = pmul(polys["W_B"][0], polys["W_B"][0])
        assert poly_moments(d, aV, 0)[0] == F(40, q)
        assert poly_moments(d, aW, 0)[0] == F(4, q)
        # and E[at (1+X)] = 0 at these corners (symmetry)
        assert poly_moments(d, polys["V_B"][0], 1)[1] == 0 and poly_moments(d, polys["W_B"][0], 1)[1] == 0
    out.append("E[(l0^2-l1^2)^2] = 40/(d(d+1)(d+2)(d+3)), E[((l0-l3)(l1-l2))^2] = 4/(...), E[at X] = 0: exact for 4 <= d <= 40")
    return out


def main():
    print("d,quantity,lower,upper")
    pi = pi_value()
    printed_floor(pi, "3.14159265358979323846264338327950288419")
    report(0, "pi", pi)
    results, lemmas = {}, {}
    gap_reason = "C is not proved to exceed both gaps"
    closing_reasons = {"the first condition of Proposition 5 is not proved",
                       "the second condition of Proposition 5 is not proved"}
    for d in DIMS:
        E0h, rem = taylor_expectation(d, F(1, 2), d)       # E_0[((1+X)/2)^(-d/2)]
        E0 = coarsen(E0h / half_power(Interval(2), d))      # E_0[(1+X)^(-d/2)]
        assert E0.width() < F(1, 10 ** 30) * E0.lo
        P = cone_fraction(d, F(1, 2), pi, E=E0h)
        dstar = coarsen((d + 1) * half_power(Interval(F(d, d + 1)), d) * E0)
        c = method_constants(d, P, pi)
        kV, kW = kappa_bounds(d, E0)
        results[d] = dict(E0=E0, P=P, dstar=dstar, kV=kV, kW=kW, **c)
        K1, C, tau, gamma = STATED[d]
        # Table 1: the truncated decimals, and the two-digit roundings (down for K_1 and gamma, up for C)
        floor_L, frac_L, dstar_text = PRINTED[d]
        assert c["k"] == floor_L
        printed_floor(c["L"] - c["k"], frac_L)
        printed_floor(dstar, dstar_text)
        assert kV.hi < kW.lo                                # the Jensen bound for kappa_V is the smaller of the two
        assert K1 == two_digits_down(min(kV.lo, kW.lo)) and C == two_digits_up(max(c["gap_q"].hi, c["gap_r"].hi))
        assert gamma == two_digits_down(c["gain"].lo)
        assert K1 <= min(kV.lo, kW.lo), "the stated K_1 exceeds the Jensen bound"
        lem = lemmas[d] = lemma_check(d, c, E0, K1, C, tau)
        assert c["gain"].lo > gamma, "the stated gain is not proved"
        # controls in this dimension: each must be refused, and for the stated reason
        refused_with({gap_reason}, lemma_check, d, c, E0, K1, max(c["gap_q"].lo, c["gap_r"].lo), tau)   # C not above the larger gap
        assert determinant_lemma_checks(d)                  # a constant below (d-1)/d fails in Lemma 5
        refused_with({"L is not strictly between consecutive integers"},
                     method_constants, d, Interval(F(1, c["k"])), pi)                                   # an integer L
        too_large = min(F(3, 8), 2 * lem["case2"] / (F(4, 3) * theta_of(d)))
        refused_with(closing_reasons, lemma_check, d, c, E0, K1, too_large, tau)                        # C beyond the certificates
        report(d, "E0", E0)
        report(d, "P_d", P)
        report(d, "floor_L", c["k"])
        report(d, "frac_L", c["L"] - c["k"])
        report(d, "linear_factor_F", dstar / ((d + 1) * half_power(Interval(F(d, d + 3)), d)))
        for name in ("L", "eps_a", "eps_b", "qm1", "rm1", "alpha", "beta", "gap_q", "gap_r", "gain"):
            report(d, name, c[name])
        report(d, "dstar", dstar)
        report(d, "bound", dstar * (1 + c["gain"]))
        report(d, "bound_minus_dstar", dstar * c["gain"])
        report(d, "kappa_V_lower", kV)
        report(d, "kappa_W_lower", kW)
        report(d, "K1_stated", K1)
        report(d, "C_stated", C)
        report(d, "tau", tau)
        report(d, "gamma_stated", gamma)
        report(d, "J_d_lower", lem["J_d"])
        report(d, "J_x_tau_lower", lem["J_tau"])
        if "x_tau" in lem:
            report(d, "x_tau", lem["x_tau"])
            report(d, "case1_lower", lem["case1"])
        report(d, "case2_lower", lem["case2"])
        report(d, "taylor_remainder_bound", rem)
        report(d, "case2_needed", lem["case2_needed"])
        print(f"PASS   d = {d}: floor L = {floor_L}, frac L >= {frac_L}, d_* >= {dstar_text}, "
              f"covering density >= (1 + {_sci(gamma, False, 2)}) d_*", file=sys.stderr)
    for line in examples(results, lemmas):
        print("PRINTED " + line, file=sys.stderr)
    print("PRINTED " + lattice_densities(pi), file=sys.stderr)
    print("PRINTED " + packing_comparison(), file=sys.stderr)
    for d, C in ((4, F("0.0080")), (5, F("0.0017"))):      # the last remark: larger constants C that are also certified
        lemma_check(d, results[d], results[d]["E0"], STATED[d][0], C, STATED[d][2])
    print("PRINTED the last remark: C = 0.0080 (d = 4) and C = 0.0017 (d = 5) also satisfy Propositions 2 and 5",
          file=sys.stderr)
    for line in controls_global(pi, results):
        print("CONTROL " + line, file=sys.stderr)
    for line in high_dimensions(pi):
        print("HIGH   " + line, file=sys.stderr)
    for d in DIMS:                                          # the bound of Proposition 6 below the Jensen bound (consistency)
        crude = F(1, 10 * d * (d + 1) * (d + 2) * (d + 3)) / half_power(Interval(2), d)
        assert crude.hi < min(results[d]["kV"].lo, results[d]["kW"].lo)
        assert 3 * results[d]["P"].hi > max(results[d]["gap_q"].hi, results[d]["gap_r"].hi)
    print("HIGH   crude K_1 bound below the Jensen bound and max gap < 3 P_d, for every 4 <= d <= 20", file=sys.stderr)
    return pi, results


if __name__ == "__main__":
    main()
