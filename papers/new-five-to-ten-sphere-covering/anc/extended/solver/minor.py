"""The device: cubic minorants of the exponential remainder, Python standard library only.

For every real v and every real x
    e^x - 1 - x = x^2 int_0^1 (1-t) e^{tx} dt  >=  p(v) x^2 + q(v) x^3,
because e^{tx} >= e^{-tv} (1 + t (x + v)).  Here g(u) = int_0^1 (1-t) e^{-tu} dt = sum_k (-u)^k/(k+2)!  is convex on R,
q(v) = -g'(v) and p(v) = g(v) + v q(v), so (p, q) is a tangent line of g.  A rational pair (p, q) is valid for all real x
exactly when G(u) = g(u) + q u - p >= 0 for all real u.

check_pair proves this for a rational pair or raises.  Two rational points u0 < u1 with G'(u0) < 0 < G'(u1) are used.  G is
convex, so G >= G(u0) left of u0, G >= G(u1) right of u1, and between them G is at least the crossing value of the two
tangents, (s1 G0 + s0 G1 - s0 s1 (u1 - u0))/(s0 + s1), s0 = -G'(u0), s1 = G'(u1).
All values of g and g' are exact rational partial sums with an exact rational bound for the tail."""
from fractions import Fraction as F
import math
KT = 90
UMAX = 16


def g_bounds(u):
    """(lo, hi) Fractions enclosing g(u)"""
    u = F(u)
    assert abs(u) <= UMAX
    s, term = F(0), F(1)
    for k in range(KT + 1):
        s += term / math.factorial(k + 2)
        term *= -u
    t = 2 * abs(u) ** (KT + 1) / math.factorial(KT + 3)
    return s - t, s + t


def q_bounds(u):
    """(lo, hi) Fractions enclosing q(u) = -g'(u) = sum_j (-1)^j (j+1) u^j/(j+3)!   (coefficients at most 1/(j+2)!)"""
    u = F(u)
    assert abs(u) <= UMAX
    s, term = F(0), F(1)
    for j in range(KT + 1):
        s += term * (j + 1) / math.factorial(j + 3)
        term *= -u
    t = 2 * abs(u) ** (KT + 1) / math.factorial(KT + 3)
    return s - t, s + t


def _solve_v(q):
    """float v with q(v) = q (only a proposal)"""
    lo, hi = -float(UMAX) + 1, float(UMAX) - 1

    def qf(v):
        if abs(v) < 0.5:
            return sum((-1) ** j * (j + 1) * v ** j / math.factorial(j + 3) for j in range(25))
        # -g'(v) for g = (e^-v - 1 + v)/v^2
        return 2 * (math.exp(-v) - 1 + v) / v ** 3 - (1 - math.exp(-v)) / v ** 2
    for _ in range(200):
        m = (lo + hi) / 2
        if qf(m) > q:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


class PairError(AssertionError):
    pass


def check_pair(p, q, h=F(1, 1 << 20)):
    """prove e^x - 1 - x >= p x^2 + q x^3 for all real x, or raise PairError.  Returns the certified slack (a Fraction >= 0)."""
    p, q = F(p), F(q)
    if q == F(1, 6):
        # tangent at u = 0: g(0) = 1/2, g'(0) = -1/6 exactly
        if p <= F(1, 2):
            return F(1, 2) - p
        raise PairError('pair (%s, 1/6): p > 1/2 = g(0), so G(0) < 0' % p)
    if not q > 0:
        raise PairError('q <= 0 is not treated')
    v = F(round(_solve_v(float(q)) * 2 ** 30), 2 ** 30)
    u0, u1 = v - h, v + h
    d0, d1 = q_bounds(u0), q_bounds(u1)
    # G'(u) = -q(u) + q
    s0lo, s0hi = d0[0] - q, d0[1] - q      # s0 = q(u0) - q > 0
    s1lo, s1hi = q - d1[1], q - d1[0]      # s1 = q - q(u1) > 0
    if not (s0lo > 0 and s1lo > 0):
        raise PairError('no bracket for the minimum of G')
    G0 = g_bounds(u0)[0] + q * u0 - p
    G1 = g_bounds(u1)[0] + q * u1 - p
    if G0 < 0 or G1 < 0:
        w = u0 if G0 < 0 else u1
        up = g_bounds(w)[1] + q * w - p
        if up < 0:
            raise PairError('pair violates the inequality: G(%.6f) <= %.3e < 0, that is e^x - 1 - x < p x^2 + q x^3 at x = %.6f' % (float(w), float(up), -float(w)))
        raise PairError('pair not proved')
    cross = s1lo * G0 + s0lo * G1 - s0hi * s1hi * (u1 - u0)
    if cross < 0:
        raise PairError('pair not proved: crossing value of the two tangents is negative')
    return min(G0, G1, cross / (s0hi + s1hi))


def make_pairs(vs, slack=F(1, 10 ** 12)):
    """rational pairs near the tangent lines at the points vs, each one proved by check_pair"""
    out = []
    for v in vs:
        v = F(v)
        q0, q1 = q_bounds(v)
        g0, g1 = g_bounds(v)
        q = F(round((q0 + q1) / 2 * 10 ** 15), 10 ** 15)
        # tangent at v with the rounded slope: p = g(v) + v q minus slack
        p = F(math.floor((g0 + v * q - slack) * 10 ** 15), 10 ** 15)
        check_pair(p, q)
        out.append((p, q))
    return out


def self_test(log=print):
    """controls: pairs with p raised or q lowered violate the inequality and must be refused, each with a witness x"""
    prs = make_pairs([F(j, 16) for j in range(0, 97)])
    ref = wit = 0
    for p, q in prs:
        for dp, dq in ((F(1, 10 ** 6), 0), (0, -F(1, 10 ** 5))):
            try:
                check_pair(p + dp, q + dq)
            except PairError as e:
                ref += 1
                wit += 'violates' in str(e)
                last = str(e)
    log('   minorant: %d pairs proved; perturbed pairs refused %d of %d (with a certified witness %d); e.g. %s' % (len(prs), ref, 2 * len(prs), wit, last))
    return ref, 2 * len(prs)


if __name__ == '__main__':
    self_test()
