"""Exit-range bootstrap: an upper bound for -c over the exit cosines c of a simplex with |Y| = eps known to be small.

x = w/|w|, w = sum_{j != i} beta_j p_j, beta >= 0, sum beta = 1, b2 = sum beta_j^2, d = sum_j Y_ij^2, m = 1 - mu >= m_lo, D = -p_i.w:
  D <= min(sqrt(d b2), eps g) - m,
  |w|^2 >= m + (1-m) b2 - b2 sqrt(2 (eps^2 - d)(1 - b2))       (increasing in m),
  (-c)^2 = D^2/|w|^2   and   (-c)^2 <= s D^2/((1-s)(1+D)^2 + s D^2)   (cap condition, increasing in D and in s).
verify_tbar(t, ...) proves -c <= t by subdividing (b2, d/eps^2) in [0,1]^2."""
from fractions import Fraction as F
import math
from iv import I, cv


def g_edge(n, x0, x1):
    """upper bound of max |Y_ij|/eps for chi in [x0, x1]: |<y, delta_e>| <= |P_E y||P_E delta_e| + |P_L y||P_L delta_e|"""
    a = (1 - cv(x0) * cv(x0)).sqrt() * cv(F(n - 3, n - 1)).sqrt() + cv(x1) * cv(F(2, n)).sqrt()
    return a.upper().mini(cv(1))


def _bound2(eps, eg, m, s, B0, B1, D0, D1):
    """upper bound of (-c)^2 on b2 in [B0, B1], d in eps^2 [D0, D1]; eps, eg points (I), m, s, B, D Fractions; None means no point with -c > 0"""
    num = (eps * cv(D1 * B1).sqrt()).upper().mini(eg) - m
    if num.hi <= 0:
        return None
    D = num.upper()
    D2 = D * D
    cap = D2 * s / ((1 + D).sqr() * (1 - s) + D2 * s)
    w2 = m + (1 - m) * B0 - (eps * B1 * (cv(2 * (1 - D0) * (1 - B0))).sqrt())
    w2 = cv(w2)
    if w2.lo > 0:
        q = D2 / w2.lower()
        return cap.upper().mini(q.upper())
    return cap.upper()


def verify_tbar(t, eps, eg, m, s, depth=9):
    """True if -c <= t is proved"""
    t2 = cv(t) * cv(t)
    stack = [(F(0), F(1), F(0), F(1), 0)]
    cnt = 0
    while stack:
        B0, B1, D0, D1, k = stack.pop()
        cnt += 1
        q = _bound2(eps, eg, m, s, B0, B1, D0, D1)
        if q is None or q.hi <= t2.lo:
            continue
        if k >= 2 * depth or cnt > 6000:
            return False
        if k % 2 == 0:
            h = (B0 + B1) / 2
            stack.append((B0, h, D0, D1, k + 1))
            stack.append((h, B1, D0, D1, k + 1))
        else:
            h = (D0 + D1) / 2
            stack.append((B0, B1, D0, h, k + 1))
            stack.append((B0, B1, h, D1, k + 1))
    return True


def float_tbar(eps, eg, m, s, N=48):
    """float maximum on a grid (proposal only)"""
    best = 0.0
    e2 = eps * eps
    for i in range(1, N + 1):
        b2 = i / N
        for j in range(0, N + 1):
            d = e2 * j / N
            D = min(math.sqrt(d * b2), eg) - m
            if D <= 0:
                continue
            cap = s * D * D / ((1 - s) * (1 + D) ** 2 + s * D * D)
            w2 = m + (1 - m) * b2 - b2 * math.sqrt(max(0.0, 2 * (e2 - d) * (1 - b2)))
            q = min(cap, D * D / w2) if w2 > 0 else cap
            if q > best:
                best = q
    return math.sqrt(best)


def tbar(eps, n, x0, x1, m, s, steps=(F(3, 1000), F(8, 1000), F(20, 1000), F(50, 1000))):
    """a Fraction t with -c <= t proved, or None.  eps: I point >= the actual eps; m <= 1 - mu; s >= s_T; chi in [x0, x1]"""
    eg = (eps * g_edge(n, x0, x1)).upper()
    t0 = float_tbar(eps.fhi(), eg.fhi(), float(m), float(s))
    for st in steps:
        t = F(math.ceil(t0 * 1000), 1000) + st
        if t >= 1:
            return None
        if verify_tbar(t, eps, eg, F(m), F(s)):
            return t
    return None
