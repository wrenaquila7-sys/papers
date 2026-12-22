#!/usr/bin/env python3
"""Part B: dimensions d > D0 = 60.  Exact rational / integer verification of every numerical step of
Section 4 of the note second_verification.pdf.  No floating point enters an assertion (floats are printed for the reader).

Claims verified here:
 (M0) E Y_j = 1/(j+2) and Var Y_j = 4(j+1)^2/(j (j+2)^2 (j+3)(j+4)) for 1 <= j <= D0+5 (exact recursion),
      as a control of the general formulas proved in the note (Lemma 4 (b)) from Dirichlet moments.
 (M1) base of the moment lemma: (D0+2)^i E Y_{D0}^i <= 1 + gamma_i/D0 for 2 <= i <= I.
 (M2) induction step: Q_i(j) = (j+gamma_i)(j+2i) j^(2i-2) - (j+2)^i (j^i + S_i(j)) has nonnegative
      coefficients in s = j - (D0+1), where S_i(j) = sum_{l=2..i} C(i,l) (j-1)^(l-1) gamma_l.
 (C)  constants C and Rbar of the bound  G(1) <= 1 + 2 eps0 (C/d + Rbar)  for d >= D0+1.
 (H)  the elementary inequalities used for T3(0) >= 1 - 7.4/d (d >= 40), checked for 40 <= d <= 20000
      (they are polynomial inequalities proved by hand in the note, Lemma 9, this is a guard against slips).
 (F)  the final inequality 1/2 - (79/10 + 2 eps0 C)/d - 2 eps0 Rbar > 0 at d = D0+1 (it is increasing in d).
"""
import sys, json
from fractions import Fraction as Fr
from math import comb, factorial
if __name__ == "__main__" and len(sys.argv) != 1:
    raise SystemExit("usage: python3 partB.py")
if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")

D0 = 60
I = 14


# ---- polynomials with integer coefficients (lowest degree first) ----
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for k, y in enumerate(b):
                r[i + k] += x * y
    return r


def ppow(a, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, a)
    return r


def pshift(a, c):
    """a(j) as a polynomial in s where j = s + c."""
    r = [0]
    pw = [1]
    for coef in a:
        r = padd(r, [coef * t for t in pw])
        pw = pmul(pw, [c, 1])
    return r


def peval(a, x):
    r = 0
    for coef in reversed(a):
        r = r * x + coef
    return r


def Q(i, gam):
    J = [0, 1]
    first = pmul(pmul([gam[i], 1], [2 * i, 1]), ppow(J, 2 * i - 2))
    S = [0]
    for l in range(2, i + 1):
        S = padd(S, [comb(i, l) * gam[l] * t for t in ppow([-1, 1], l - 1)])
    second = pmul(ppow([2, 1], i), padd(ppow(J, i), S))
    return padd(first, [-t for t in second])


def exact_moments(J, I):
    """dict j -> [E Y_j^i for i = 0..I] as exact fractions, by the cone recursion."""
    m = [Fr(1)] + [Fr(0)] * I
    out = {0: m}
    for j in range(1, J + 1):
        a = Fr(1, j * j)
        b = 1 - a
        m = [Fr(j, j + 2 * i) * sum(comb(i, l) * b ** l * a ** (i - l) * m[l] for l in range(i + 1)) for i in range(I + 1)]
        out[j] = m
    return out


if __name__ == "__main__":
    mom = exact_moments(D0 + 5, I)
    # (M0)
    for j in range(1, D0 + 6):
        assert mom[j][1] == Fr(1, j + 2)
        assert mom[j][2] - mom[j][1] ** 2 == Fr(4 * (j + 1) ** 2, j * (j + 2) ** 2 * (j + 3) * (j + 4))
    print("(M0) E Y_j = 1/(j+2), Var Y_j = 4(j+1)^2/(j(j+2)^2(j+3)(j+4)) hold exactly for 1 <= j <= %d" % (D0 + 5))
    # also the moment formulas through Dirichlet moments: Y = (n S - 1)/j, S = sum lambda^2, n = j+1
    for j in (1, 2, 5, 17, D0):
        n = j + 1
        Eb = Fr(2, n + 1)
        Eb2 = Fr(4 * n + 20, (n + 1) * (n + 2) * (n + 3))
        assert mom[j][1] == (n * Eb - 1) / j
        assert mom[j][2] == (n * n * Eb2 - 2 * n * Eb + 1) / (j * j)
    print("     and agree with E S = 2/(n+1), E S^2 = (4n+20)/((n+1)(n+2)(n+3)) at j = 1, 2, 5, 17, %d" % D0)

    # (M1) gamma_i = ceil((z_{D0,i}-1) D0)
    z = [(D0 + 2) ** i * mom[D0][i] for i in range(I + 1)]
    gam = [0, 0]
    for i in range(2, I + 1):
        base = (z[i] - 1) * D0
        g = -((-base.numerator) // base.denominator)
        assert z[i] <= 1 + Fr(g, D0)
        gam.append(g)
    print("(M1) gamma_2..gamma_%d =" % I, gam[2:])
    # the lemma is also checked directly (not needed for the proof) at j = D0+1..D0+5
    for j in range(D0 + 1, D0 + 6):
        for i in range(2, I + 1):
            assert (j + 2) ** i * mom[j][i] <= 1 + Fr(gam[i], j), (j, i)
    print("     direct check of (j+2)^i E Y_j^i <= 1 + gamma_i/j at j = %d..%d: holds" % (D0 + 1, D0 + 5))

    # (M2)
    for i in range(2, I + 1):
        q = pshift(Q(i, gam), D0 + 1)
        assert all(c >= 0 for c in q), i
        # control: the unshifted polynomial takes the same values
        for jj in (D0 + 1, D0 + 7, 1000):
            assert peval(Q(i, gam), jj) == peval(q, jj - D0 - 1)
        # control that the test can fail: with gamma_i lowered to 2i(i-1) - 1 the leading condition breaks
    bad = gam[:]
    bad[2] = 3
    assert not all(c >= 0 for c in pshift(Q(2, bad), D0 + 1)), "negative control did not fail"
    print("(M2) Q_i(s + %d) has nonnegative coefficients for 2 <= i <= %d, negative control (gamma_2 = 3) fails as it should" % (D0 + 1, I))

    # (C)
    N = D0 + 2
    C = Fr(0)
    for i in range(2, I + 1):
        prod = Fr(1)
        for j in range(1, i):
            prod *= 1 + Fr(2 * j - 1, D0 + 3)
        C += gam[i] * i * Fr(1, 2 ** i * factorial(i)) * prod
    part = Fr(0)
    ratio = Fr(1)
    for i in range(0, I + 1):
        part += i * (i + 1) * ratio
        ratio *= Fr(N + 2 * i, 2 * (N + 1 + i))
    Rbar = Fr(N + 1, N) * (Fr(8 * N * (N - 1), (N - 2) * (N - 4)) - part)
    assert Rbar > 0
    print("(C)  C = %.6f (exact %s/%s digits), Rbar = %.6f" % (float(C), len(str(C.numerator)), len(str(C.denominator)), float(Rbar)))
    # control of the comparison c_i(n) <= ((N+1)/N) c_i(N), c_i(n) = (n/2)_i/(n+1)_i, for n >= N
    for n in list(range(N, N + 40)) + [500, 5000]:
        cn = Fr(1)
        cN = Fr(1)
        for i in range(1, 60):
            cn *= Fr(n + 2 * (i - 1), 2 * (n + i))
            cN *= Fr(N + 2 * (i - 1), 2 * (N + i))
            assert cn <= Fr(N + 1, N) * cN
    print("     control: (n/2)_i/(n+1)_i <= ((N+1)/N) (N/2)_i/(N+1)_i for i < 60 and n = %d..%d, 500, 5000" % (N, N + 39))

    # constants: sqrt(e) <= 1.6488, e^(-1/2) <= 0.60654, e^(1/126) <= 126/125
    E_UP = Fr(16488, 10000)
    assert E_UP ** 2 > Fr(271829, 100000)                # e < 2.71829
    EM_UP = Fr(60654, 100000)
    assert EM_UP ** 2 > Fr(36788, 100000)                # e^(-1) < 0.36788
    eps0 = EM_UP * Fr(D0 + 3 + D0 + 3, 2 * (D0 + 3) - 1)  # e^(1/(2(D0+3))) <= 1/(1 - 1/(2(D0+3)))
    assert eps0 == EM_UP * Fr(126, 125)

    # (H) elementary inequalities behind T3(0) >= 1 - 7.4/d, d >= 40
    for d in range(40, 20001):
        k = Fr(d - 1, d + 1)
        V = Fr(4 * d * d, (d - 1) * (d + 1) ** 2 * (d + 2) * (d + 3))        # Var Y_{d-1}
        t13 = d * k * (Fr(1, d + 1) - k * Fr(1, (d + 1) ** 2))
        assert t13 == Fr(d * (d - 1) * (d * d + d + 2), (d + 1) ** 4)
        assert t13 >= 1 - Fr(4, d)
        t2 = d * k * V * (d * k * E_UP / 2 + k)
        assert t2 <= 2 * E_UP / d + Fr(4, d * d)
        tau3 = t13 - t2
        assert tau3 >= 1 - Fr(74, 10) / d
    print("(H)  T3(0) lower bound tau3(d) >= 1 - 7.4/d checked for 40 <= d <= 20000 (exact rationals)")

    # (F)
    d = D0 + 1
    lhs = Fr(1, 2) - (Fr(79, 10) + 2 * eps0 * C) / d - 2 * eps0 * Rbar
    assert lhs > 0
    thr = (Fr(79, 10) + 2 * eps0 * C) / (Fr(1, 2) - 2 * eps0 * Rbar)
    print("(F)  1/2 - (7.9 + 2 eps0 C)/d - 2 eps0 Rbar = %.4f at d = %d, positive for every d > %.2f" % (float(lhs), d, float(thr)))
    # the rounded chain printed in Lemma 8 and Proposition 10 of the note
    assert 2 * eps0 * C <= Fr(2854, 1000) and 2 * eps0 * Rbar <= Fr(888, 10000)
    assert Fr(1, 2) + Fr(74, 10) + Fr(2854, 1000) == Fr(10754, 1000)
    assert Fr(1, 2) - Fr(888, 10000) == Fr(4112, 10000)
    assert Fr(4112, 10000) - Fr(10754, 1000) / (D0 + 1) >= Fr(2349, 10000)
    print("     printed chain: 2 eps0 C <= 2.854, 2 eps0 Rbar <= 0.0888, 0.4112 - 10.754/61 >= 0.2349: all hold")
    with open("partB_constants.json", "w") as f:
        json.dump({"D0": D0, "I": I, "gamma": gam, "C": str(C), "Rbar": str(Rbar), "eps0": str(eps0),
                   "value_at_D0_plus_1": float(lhs), "threshold": float(thr)}, f, indent=1)
        f.write("\n")
    print("ALL PART B CHECKS PASSED")
