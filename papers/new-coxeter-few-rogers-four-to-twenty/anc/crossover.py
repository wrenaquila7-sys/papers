"""The comparison stated in Remark 4 (the asymptotic bound) of the paper
"Improving the simplex bound for ball coverings in dimensions four to twenty" (W. Aquila, December 2026).

Run with  python3 -I -B anc/crossover.py  from the source directory. Standard library only, a few seconds.

Claim. Put M_d = (d+1)(1+3/d)^(-d/2) and F_d = d_*(d)/M_d, where d_*(d) is the simplex bound. Then
    F_d > 1 + 10^-5  for every integer 10000 <= d <= 49986,   and   F_d < 1 + 10^-5  for every integer d >= 49987.
So the bound (1 + 10^-5) M_d exceeds d_*(d) exactly from d = 49987 on.

Method. By (2) of the paper F_d = E_0[(1 + z)^(-p)], p = d/2, z = (X - x0)/(1 + x0), x0 = 2/(d+1), where
X = |lambda|^2 for lambda uniform on the standard simplex in R^d. Since 1/d <= X, we have 1 + z >= (d+1)^2/(d(d+3)).
Taylor's formula at z = 0 with Lagrange remainder gives, with T_k = binom(-p, k) E_0[z^k],
    1 + T_2 + ... + T_5  <=  F_d  <=  1 + T_2 + ... + T_5 + c_d T_6,   c_d = (d(d+3)/(d+1)^2)^(p+6),
because the sixth derivative of (1+z)^(-p) is positive and decreasing (T_1 = 0, T_6 >= 0). For d >= 60,
c_d <= (1 + 1/d)^(d/2+6) <= exp(1/2 + 6/d) <= exp(3/5) < 2.
The T_k are rational functions of d. Their closed forms below are verified against exact moments (step 1).
"""
import sys
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise SystemExit("Run without -O or -OO. All assertions must be active.")

EPS = F(1, 100000)
CUT = 49987


def terms(d):
    """The closed forms of T_2, ..., T_6 as exact rationals."""
    p = d * (d - 1)
    return (F(p, 2 * (d + 3) ** 3),
            -F(p * (5 * d - 7), 3 * (d + 3) ** 4 * (d + 5)),
            F(p * (d ** 3 + 98 * d ** 2 - 185 * d + 78), 8 * (d + 3) ** 5 * (d + 5) * (d + 7)),
            -F(p * (25 * d ** 4 + 3259 * d ** 3 - 9511 * d ** 2 + 7229 * d - 186),
               30 * (d + 3) ** 6 * (d + 5) * (d + 7) * (d + 9)),
            F(p * (3 * d ** 6 + 1082 * d ** 5 + 174922 * d ** 4 - 675396 * d ** 3 + 845483 * d ** 2 - 253430 * d - 133752),
              144 * (d + 3) ** 7 * (d + 5) * (d + 7) * (d + 9) * (d + 11)))


def moments_X(d, K):
    """E_0[X^j] for j = 0..K (Lemma 3 of the paper): j! (d-1)!/(d-1+2j)! [t^j] (sum_m (2m)!/m! t^m)^d."""
    h = [factorial(2 * m) // factorial(m) for m in range(K + 1)]
    power = [1] + [0] * K
    for _ in range(d):
        power = [sum(power[i] * h[j - i] for i in range(j + 1)) for j in range(K + 1)]
    return [F(factorial(j) * factorial(d - 1) * power[j], factorial(d - 1 + 2 * j)) for j in range(K + 1)]


def terms_from_moments(d):
    x0 = F(2, d + 1)
    m = moments_X(d, 6)
    out = []
    for k in range(2, 7):
        central = sum(comb(k, j) * (-x0) ** (k - j) * m[j] for j in range(k + 1))
        binom = F(1)
        for i in range(k):
            binom *= F(-d - 2 * i, 2 * (i + 1))             # binom(-d/2, k)
        out.append(binom * central / (1 + x0) ** k)
    return tuple(out)


def cleared(d, upper):
    """A positive multiple of (lower sum - 1 - EPS), or of (1 + EPS - upper sum) with c_d replaced by 2."""
    q = (d + 3) ** 7 * (d + 5) * (d + 7) * (d + 9) * (d + 11)
    T = terms(d)
    value = q * (sum(T[:4]) + (2 * T[4] if upper else 0) - EPS)
    return -value if upper else value


def sci(x, up, digits=7):
    """A decimal string with the given number of significant digits, rounded down (up=False) or up (up=True)."""
    x = F(x)
    assert x != 0
    sign, ax = (-1 if x < 0 else 1), abs(x)
    e = 0
    while F(10) ** e > ax:
        e -= 1
    while F(10) ** (e + 1) <= ax:
        e += 1
    scale = F(10) ** (digits - 1 - e)
    away = up if sign > 0 else not up
    m = -((-ax * scale).__floor__()) if away else (ax * scale).__floor__()
    text = str(m)
    return ("-" if sign < 0 else "") + text[0] + "." + text[1:] + "e" + str(e + len(text) - digits)


def main():
    # Step 1. Both sides of each closed form, multiplied by (d+3)^k d(d+1)...(d+2k-1), are polynomials in d of
    # degree at most 4k <= 24: by Lemma 3, d(d+1)...(d+2j-1) E_0[X^j] is a polynomial of degree at most j. So
    # agreement at the 25 integers d = 2, ..., 26 proves the closed forms for every d.
    for d in range(2, 27):
        assert terms(d) == terms_from_moments(d), d
    print("closed forms of T_2, ..., T_6: equal to the exact moments at d = 2, ..., 26, hence for every d")
    # Step 2. exp(3/5) < 2, so that c_d < 2 for d >= 60.
    e35 = sum(F(3, 5) ** k / factorial(k) for k in range(20)) + F(3, 5) ** 20 / factorial(20) * 2
    assert e35 < 2
    # Step 3. The lower sum exceeds 1 + EPS at every integer 10000 <= d <= CUT - 1.
    assert all(cleared(d, False) > 0 for d in range(10000, CUT))
    print("1 + T_2 + ... + T_5 > 1.00001 for every integer 10000 <= d <= %d" % (CUT - 1))
    # Step 4. N(d) = cleared(d, True) is a polynomial in d of degree at most 11. All its forward differences of
    # orders 0..11 at d = CUT are positive, so by Newton's formula N(CUT + m) > 0 for every integer m >= 0.
    row = [cleared(CUT + j, True) for j in range(12)]
    order = 0
    while row:
        assert row[0] > 0, order
        row = [y - x for x, y in zip(row, row[1:])]
        order += 1
    assert order == 12
    print("1 + T_2 + ... + T_5 + 2 T_6 < 1.00001 for every integer d >= %d" % CUT)
    for d in (CUT - 1, CUT):
        T = terms(d)
        lo, hi = sum(T[:4]) - EPS, sum(T[:4]) + 2 * T[4] - EPS
        print("d = %d: F_d - 1.00001 lies between %s and %s" % (d, sci(lo, False), sci(hi, True)))
    print("PASS   (1 + 1e-5)(d+1)(1+3/d)^(-d/2) > d_*(d) exactly for d >= %d, among the integers d >= 10000" % CUT)


if __name__ == "__main__":
    main()
