"""Exact examples for the four weights and the two ladder coordinates.

Run with python3 -I -B anc/identities.py. For theta = a/b use the
rational arguments u = x**b and z = t**b so u**theta = x**a.
All operations, including limits at repeated arguments, are rational.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd


POINTS = tuple(map(F, ("1/4", "2/5", "2/3", "6/7", "1", "3/2", "9/8", "2")))


def pair(a, b, x):
    """Return v_(a/b)(x**b)."""
    c = (x**a - 1) / (x**(a+b) - 1) if x != 1 else F(a, a+b)
    return x**b * c, c


def diff(a, b, x, t):
    if x == t:
        return F(a, b) * x**(a-b)
    return (x**a - t**a) / (x**b - t**b)


def weight(a, b, x, t):
    numerator = diff(a, b, x, F(1)) * diff(a, b, F(1), t)
    return numerator / (numerator + diff(a, b, x, t))


def secant(a, b, x, t):
    """R at (x**b, t**b), including the derivative for a zero chord."""
    A, B = pair(a, b, x)
    N, M = pair(a, b, t)
    if A+B != M+N:
        return 8*(M*N - A*B) / (A+B - M-N)
    if x == 1:
        k = F(a, b)
        return 4*k*(1+2*k)/(1-k*k)
    dB = (a*x**(a-1) - B*(a+b)*x**(a+b-1)) / (x**(a+b)-1)
    dA = b*x**(b-1)*B + x**b*dB
    return -8*(dA*B + A*dB)/(dA + dB)


def examples(a, b, x, t, runs):
    A, B = pair(a, b, x)
    M, N = pair(a, b, 1/t)
    k = weight(a, b, x, t)
    alpha, beta = (A+B)/2, (M+N)/2
    h, j = A-B, M-N
    assert (h+j)*k == j*alpha + h*beta
    assert k > 0
    assert k == weight(a, b, 1/x, 1/t)
    assert 1-k == weight(b, a, x, t)
    assert pair(b, a, x) == (1-B, 1-A)
    assert pair(b, a, 1/t) == (1-N, 1-M)
    d = diff(a, b, x, F(1))
    assert 1/A - 1 == 1/(x**b*d)
    assert 1/B - 1 == x**a/d
    gap = alpha + beta - 2*k
    if a <= b:
        # At theta = 1 the average is exact. Below one the only
        # equality case is the vanishing of the completed square.
        assert gap >= 0
        assert (gap == 0) == (a == b or h == j)
        runs["average"] += 1
    if a < b:
        r = secant(a, b, x, t)
        assert r > 0
        assert gap == (h-j)**2 / (4*(alpha+beta)+r)
        assert r == secant(a, b, t, x)
        runs["completion"] += 1
        if x == t == 1:
            # Put x = exp(2h). The common factor of the pair is
            # sinh(a*h)/sinh((a+b)*h) = c0 + c2*h**2 + O(h**4).
            # R is -8 times the ratio of the h**2 coefficients of
            # the product and sum of the pair.
            c0 = F(a, a+b)
            c2 = c0 * (a*a - (a+b)**2) / 6
            assert r * (2*c2 + b*b*c0) == -16*c0*c2
            runs["coincident"] += 1
    if t < 1:
        J = 1/(1-t**b) + t**a/(1-t**a)
        assert J*(1-t**b) == 1/M
        assert J*(1-t**b)/t**b == 1/N
        plus = (x**a-t**a)/(1-t**a)
        assert plus == (x**b-t**b)/(1-t**b)*diff(a,b,x,t)/diff(a,b,t,F(1))
        minus = (1-(x*t)**a)/(1-t**a)
        factor = diff(a,b,x,1/t)/diff(a,b,1/t,F(1))
        assert minus == (1-(x*t)**b)/(1-t**b)*factor
        runs["ladder"] += 1


def scaling(a, c, b, x, t):
    """Use a common denominator for theta = a/b and kappa = c/b."""
    Z = pair(a, b, x) + pair(a, b, 1/t)
    Z0 = pair(c, b, x) + pair(c, b, 1/t)
    d = min(Z[0]/Z0[0], Z[2]/Z0[2])
    assert d > 0 and all(v < w for v, w in zip(Z, Z0))
    assert all(v >= d*w for v, w in zip(Z, Z0))
    assert secant(a, b, x, t) <= d * secant(c, b, x, t)


def main():
    runs = Counter()
    count = reduced = 0
    for a, b in product(range(1, 7), repeat=2):
        if gcd(a, b) != 1:
            continue
        for x, t in product(POINTS, repeat=2):
            examples(a, b, x, t, runs)
            count += 1
            for c in range(a+1, b):
                scaling(a, c, b, x, t)
                reduced += 1
    assert (count, reduced) == (1472, 832)
    assert runs == {
        "average": 768, "completion": 704, "coincident": 11, "ladder": 736
    }, runs
    print("Exact weight examples", count)
    print("Exact parameter reductions", reduced)
    for name, total in runs.items():
        print(name, total)


if __name__ == "__main__":
    main()
