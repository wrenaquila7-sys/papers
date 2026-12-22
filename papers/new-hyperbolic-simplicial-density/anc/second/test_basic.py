#!/usr/bin/env python3
"""Controls for the certificate code (mcert.py, cert.py).  These controls use floats for comparison.
 1. interval moments enclose the exact values E Y_j = 1/(j+2) and E Y_j^2 (Lemma 4 (b) of the note), and exact
    fractions from the recursion at higher order,
 2. the three closed hypergeometric sums used for crude tails agree with long partial sums,
 3. the certified bounds of cert.py lie on the right side of, and close to, an independent floating
    evaluation of T1+T2+T3 and of G (separate float recursion for the moments, long float series),
 4. the tail bounds for B'(1) dominate the tail of the float series."""
import math
import sys
from fractions import Fraction
from math import comb
from pathlib import Path
if len(sys.argv) != 1:
    raise SystemExit("usage: python3 test_basic.py")
if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from mcert import IV, ONE, fl, ce, moments, mom_iv, tail_Bprime_at_one, gamma_lower
from cert import Cert
if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")

# ---- 1
K = 40
mom = moments(8, K + 2)
for j in range(1, 9):
    e1 = Fraction(1, j + 2)
    e2 = Fraction(4 * (j + 1) ** 2, j * (j + 2) ** 2 * (j + 3) * (j + 4)) + e1 * e1
    for i, e in ((1, e1), (2, e2)):
        m = mom_iv(mom, j, i)
        assert m.lo <= fl(e.numerator, e.denominator) and ce(e.numerator, e.denominator) <= m.hi
        assert m.hi - m.lo < 1 << 40
ex = [Fraction(1)] + [Fraction(0)] * 12
for j in range(1, 7):
    a = Fraction(1, j * j)
    ex = [Fraction(j, j + 2 * i) * sum(comb(i, l) * (1 - a) ** l * a ** (i - l) * ex[l] for l in range(i + 1)) for i in range(13)]
for i in range(13):
    m = mom_iv(mom, 6, i)
    assert m.lo <= fl(ex[i].numerator, ex[i].denominator) and ce(ex[i].numerator, ex[i].denominator) <= m.hi
print("1. interval moments enclose exact values (E Y_j, E Y_j^2 for j <= 8, E Y_6^i for i <= 12)")

# ---- 2
for n in (6, 9, 20):
    p = n / 2
    s2 = 0.0
    r = 1.0
    for i in range(0, 400000):
        s2 += i * (i + 1) * r
        r *= (p + i) / (n + 1 + i)
    assert abs(s2 - 8 * n * (n - 1) / ((n - 2) * (n - 4))) < 2e-3 * s2
for d in (6, 9, 20):
    q = d / 2
    s1 = 0.0
    s2 = 0.0
    r1 = 1.0
    r2 = 1.0 / (d + 1)
    for i in range(0, 400000):
        s1 += (i + 1) * r1
        r1 *= (q + i) / (d + 1 + i)
        s2 += (i + 1) * (i + 2) * r2
        r2 *= (q + 1 + i) / (d + 2 + i)
    assert abs(s1 - 4 * (d - 1) / (d - 2)) < 1e-6 * s1
    assert abs(s2 - 16 * (d - 1) / ((d - 2) * (d - 4))) < 2e-3 * s2
assert abs(float(gamma_lower(Fraction(5, 2))) - math.gamma(2.5)) < 1e-4 and float(gamma_lower(Fraction(5, 2))) <= math.gamma(2.5)
assert gamma_lower(Fraction(6)) == 120
print("2. closed forms of the three hypergeometric sums and the Gamma lower bound agree with floats")


# ---- 3, 4: independent float evaluation
def float_moments(jmax, KK):
    m = [1.0] + [0.0] * KK
    out = {0: m}
    for j in range(1, jmax + 1):
        b = 1.0 - 1.0 / (j * j)
        new = []
        for i in range(KK + 1):
            # binomial weights by logs
            s = 0.0
            for l in range(i + 1):
                if b == 0.0:
                    w = 1.0 if l == 0 else 0.0
                else:
                    w = math.exp(math.lgamma(i + 1) - math.lgamma(l + 1) - math.lgamma(i - l + 1)
                                 + l * math.log(b) + (i - l) * math.log(1.0 / (j * j)))
                s += w * m[l]
            new.append(j / (j + 2.0 * i) * s)
        m = new
        out[j] = m
    return out


def float_terms(d, x, fm, KK):
    n = d + 1
    k = (d - 1) / n
    m = 2 * d - (d - 1) * x
    y = n * x / m
    a = 1.0
    A = 0.0
    Ap = 0.0
    for i in range(0, 4000):
        A += a * y ** i
        if i >= 1:
            Ap += i * a * y ** (i - 1)
        a *= (2 * i + 1) / (d + 2 * i + 2)
    T2 = 2 * Ap / A * 2 * d * n / m ** 2
    c = (1 - x) * k
    co = 1.0
    cn = 1.0
    D = 0.0
    N = 0.0
    for i in range(0, KK):
        D += (-1) ** i * co * c ** i * fm[d - 1][i]
        N += (-1) ** i * cn * c ** i * fm[d - 1][i + 1]
        co *= (d / 2 + i) / (i + 1)
        cn *= (d / 2 + 1 + i) / (i + 1)
    T3 = d * k * N / D
    cb = 1.0
    B = 0.0
    Bp = 0.0
    for i in range(0, KK + 1):
        B += cb * fm[d][i] * x ** i
        if i >= 1:
            Bp += i * cb * fm[d][i] * x ** (i - 1)
        cb *= (n / 2 + i) / (i + 1)
    return (d - 1) / m + T2 + T3, 2 * Bp / B


KK = 300
fm = float_moments(8, KK + 1)
worst = 0.0
for d in (4, 5, 8):
    C = Cert(d, 64)
    for x in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(3, 4)):
        S, _ = C.lower_sum(x)
        g, _ = C.G_upper(x)
        fS, fG = float_terms(d, float(x), fm, KK)
        assert S / ONE <= fS + 1e-9 and g / ONE >= fG - 1e-9, (d, x)
        worst = max(worst, fS - S / ONE, g / ONE - fG)
        assert fS - S / ONE < 2e-3 and g / ONE - fG < 5e-2, (d, x, fS - S / ONE, g / ONE - fG)
print("3. certified bounds are on the correct side of the float values at 12 points, largest distance %.2e" % worst)
for d, K0 in ((4, 64), (5, 64), (6, 32), (8, 32)):
    n = d + 1
    cb = 1.0
    tail = 0.0
    for i in range(0, KK + 1):
        if i > K0:
            tail += i * cb * fm[d][i]
        cb *= (n / 2 + i) / (i + 1)
    best, cands = tail_Bprime_at_one(d, K0)
    # the float tail stops at KK, so it is a lower estimate of the true tail, every candidate must exceed it
    assert all(float(v) > tail for v in cands.values()), (d, cands, tail)
print("4. both tail bounds for B'(1) exceed the float partial tails (d = 4, 5, 6, 8)")
print("ALL CONTROLS PASSED")
