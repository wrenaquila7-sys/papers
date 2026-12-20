"""Exact rational computations for The simplex bound for coverings of hyperbolic space.

Run with python3 -I -B anc/replay.py (Python 3.8 or later).
"""
from fractions import Fraction as Q
from itertools import accumulate
from math import comb


def density_table():
    """Compute the minima in the finite part of the monotonicity proof."""
    degree = 32
    # The radial recursion discards the positive-order moments at d = 0.
    moments = [Q(1)] * (degree + 1)
    for d in range(1, 13):
        n = d + 1
        moments = [
            Q(d, (d + 2*i)*d**(2*i)) *
            sum(comb(i, j)*(d*d - 1)**j*moments[j] for j in range(i + 1))
            for i in range(degree + 1)
        ]
        assert moments[0] == 1 and moments[1] == Q(1, d + 2)
        if d < 4:
            continue

        a, b = [Q(1)], [Q(1)]
        factor = Q(1)
        for i in range(1, degree + 1):
            a.append(a[-1]*Q(2*i - 1, d + 2*i))
            factor *= Q(n + 2*i - 2, 2*i)
            b.append(factor*moments[i])

        # h majorises twice the derivative of the radial function.
        h = [2*i*a[i] for i in range(1, degree + 1)]
        h.append(Q(2*d, (d - 1)*(d - 3)) - sum(h))
        assert h[-1] > 0
        r = Q(d*(d - 1), n*n)

        # P = 2 b' a - b (h + R a).
        polynomial = [Q(0)] * (2*degree + 1)
        for i, bi in enumerate(b):
            for j, aj in enumerate(a):
                if i:
                    polynomial[i+j-1] += 2*i*bi*aj
                polynomial[i+j] -= bi*(h[j] + r*aj)
        smallest = min(accumulate(polynomial))
        if smallest != Q(d - 1, n*n*(d + 2)) or smallest <= 0:
            raise ArithmeticError((d, smallest))
        print(f"d = {d:2d}    minimum of {len(polynomial)} prefix sums = {smallest}")


def tetrahedral_density():
    """Bound the reciprocal series using integer rounding and telescoping."""
    n = 2048
    scale = 10**15
    partial = sum(
        (scale*(6*j + 3)) // ((3*j + 1)**2 * (3*j + 2)**2)
        for j in range(n)
    )
    lower = Q(partial, scale)
    upper = lower + Q(n, scale) + Q(1, (3*n + 1)**2)
    if not Q(1279914, 10**6) < 1/upper < 1/lower < Q(1279915, 10**6):
        raise ArithmeticError((lower, upper))
    print("1.279914 < D_3(infinity) < 1.279915")


if __name__ == "__main__":
    density_table()
    tetrahedral_density()
