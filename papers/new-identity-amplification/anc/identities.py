"""Rational examples for the square completion and complementary powers.

Run with python3 -I -B anc/identities.py. Write kappa = a/b and x = z**b.
The argument of the complementary pair is z**(-a).
"""

from fractions import Fraction as F
from math import gcd


def example(a, b, z):
    k = F(a, b)
    x = z**b
    B = (z**a-1)/(z**(a+b)-1) if x != 1 else k/(1+k)
    A = x*B
    d = (z**a-1)/(x-1) if x != 1 else k
    Q = z**(b-a)*d
    K = Q/(1+Q)
    S, h = A+B, A-B
    R = 8*A*B/(1-S)
    assert 0 < S < 1
    assert 1/A-1 == 1/(x*d) and 1/B-1 == z**a/d
    assert 2*K == (1+S)/2 - (h-1)**2/(2*(1+S)+R)
    assert 4*K < 1+S
    y = (1-h)/(2*(1+S)+R)
    assert 4*K == A*(1+2*y)**2 + (B+1)*(1-2*y)**2 + 2*R*y*y
    f = (z**a-1)/(1-z**(a-b)) if x != 1 else k/(1-k)
    assert 8*B*f == R > 0
    v = z**(-a)
    B2 = (z**(-b)-1)/(z**(-a-b)-1) if v != 1 else 1/(1+k)
    d2 = (z**(-b)-1)/(v-1) if v != 1 else 1/k
    assert (1-A, 1-B) == (v*B2, B2)
    assert 1-K == d2/(1+d2)
    for c in (F(1, 8), F(3, 5), F(999, 1000)):
        assert 8*c*c*A*B/(1-c*S) < c*R


def main():
    count = 0
    for a in range(1, 13):
        for b in range(a+1, 14):
            if gcd(a, b) != 1:
                continue
            for z in map(F, ("1", "2", "5", "1/2", "2/5", "12/13", "19/10")):
                example(a, b, z)
                count += 1
    print("Exact square and complement examples", count)


if __name__ == "__main__":
    main()
