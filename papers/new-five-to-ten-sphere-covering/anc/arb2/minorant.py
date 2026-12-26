# minorant.py - pairs (p, q), 0 < q <= 1/6, p <= 1/2, with   e^x - 1 - x >= p x^2 + q x^3   for ALL real x.
# Proof scheme.  x >= 0: e^x - 1 - x >= x^2/2 + x^3/6 >= p x^2 + q x^3.   x = -u < 0: we need g(u) = e^-u - 1 + u - p u^2 + q u^3 >= 0.
#   (a) 0 < u <= u0 := (1/2 - p)/(1/6 - q):  e^-u - 1 + u >= u^2/2 - u^3/6, so g >= u^2 ((1/2 - p) - (1/6 - q) u) >= 0;
#   (b) u >= p/q:  e^-u - 1 + u >= 0 and q u^3 >= p u^2;
#   (c) u0 <= u <= p/q: ball arithmetic with bisection, g > 0.
from flint import arb, fmpq
from core import *
import math


def verify_pair(p, q, maxcells=200000):
    """p, q exact rationals; returns the number of boxes used in (c), raises if not verified"""
    assert 0 < q <= fmpq(1, 6) and p <= fmpq(1, 2)
    if q == fmpq(1, 6):
        assert p == fmpq(1, 2)
        return 0
    assert p < fmpq(1, 2)
    P, Q = arb(p), arb(q)
    lo = (fmpq(1, 2) - p) / (fmpq(1, 6) - q)
    hi = p / q
    if lo >= hi:
        return 0
    stack = [(lo, hi)]
    cnt = 0
    while stack:
        a, b = stack.pop()
        cnt += 1
        if cnt > maxcells:
            raise AssertionError("pair not verified")
        m = (a + b) / 2
        r = arb((b - a) / 2)
        u = arb(m)
        box = u + r * UNIT
        # centred form of second order: g(u) >= g(m) - |g'(m)| r - sup|g''| r^2/2
        em = (-u).exp()
        g0 = em - 1 + u - P * u * u + Q * u ** 3
        g1 = -em + 1 - 2 * P * u + 3 * Q * u * u
        g2 = (-box).exp() - 2 * P + 6 * Q * box
        low = g0 - g1.abs_upper() * r - g2.abs_upper() * r * r / 2
        if low > 0:
            continue
        assert not (g0 < 0), "counterexample"
        stack.append((a, m))
        stack.append((m, b))
    return cnt


def float_p(q):
    """floating point inf over u > 0 of (e^-u - 1 + u + q u^3)/u^2"""
    f = lambda u: (math.expm1(-u) + u + q * u ** 3) / (u * u)
    best = 0.5
    u = 0.02
    while u < 0.6 / q + 1:
        best = min(best, f(u))
        u *= 1.002
    return best


def table(K=48):
    """verified pairs for q = j/(6K), j = 1..K"""
    out = []
    boxes = 0
    for j in range(1, K + 1):
        q = fmpq(j, 6 * K)
        if j == K:
            p = fmpq(1, 2)
        else:
            f = float_p(j / (6 * K))
            p = fmpq(int(math.floor((f - 2e-6) * 10 ** 6)), 10 ** 6)
            p = min(p, fmpq(499999, 10 ** 6))
        boxes += verify_pair(p, q)
        out.append((p, q))
    return out, boxes


if __name__ == '__main__':
    t, b = table()
    print("verified pairs (p, q):", [(round(float(arb(p)), 5), round(float(arb(q)), 5)) for p, q in t], "boxes", b)
    # negative control: p too large by 1e-3 must be refused
    for j in (5, 20, 40):
        q = fmpq(j, 288)
        p = fmpq(int((float_p(j / 288) + 1e-3) * 10 ** 6), 10 ** 6)
        try:
            verify_pair(p, q)
            print("NEGATIVE CONTROL FAILED", j)
        except AssertionError as e:
            print("negative control q =", q, ": refused (%s)" % e)
