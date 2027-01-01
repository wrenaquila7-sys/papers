"""Enclose the illustrations of the jump by rational arithmetic (Python 3.9+).

If the raw half-density is proportional to (1-u*y)^p on [0,1], M_j
is its unnormalised j-th moment. H_j uses the factor (1-y*y) and
exponent p-1. R=H_1/H_0, T=b*R and b^2=M_0/M_2. At a stationary
point the squared height relative to the uniform height is
3*M_2*(1-u*R)^(2*p)/M_0^3. Only integer dimensions enter this file.
"""
from fractions import Fraction as Q
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


def data(p, u):
    def moment(a, j):
        return sum(Q(comb(a, i), j + i + 1) * (-u)**i for i in range(a + 1))
    return (moment(p, 0), moment(p, 2),
            moment(p - 1, 0) - moment(p - 1, 2),
            moment(p - 1, 1) - moment(p - 1, 3))


def residual(p, u, tie):
    m0, m2, h0, h1 = data(p, u)
    r = h1 / h0
    if tie:
        return 3 * m2 * (1 - u * r)**(2*p) / m0**3 - 1
    return Q(27, 64) - m0 / m2 * r**2


def enclose(p, tie):
    # For p=5,9 the theorem gives one interior zero, from + to -.
    lo, hi = Q(1, 1000), Q(1)
    assert residual(p, lo, tie) > 0 > residual(p, hi, tie)
    for _ in range(68):
        mid = (lo + hi) / 2
        if residual(p, mid, tie) > 0:
            lo = mid
        else:
            hi = mid
    assert residual(p, lo, tie) > 0 >= residual(p, hi, tie)
    # All four integrals are positive and nonincreasing in u.
    a, b, c, d = data(p, hi)
    A, B, C, D = data(p, lo)
    assert 0 < a <= A and 0 < b <= B and 0 < c <= C and 0 < d <= D
    r0, r1 = d / C, D / c
    assert 0 < r0 <= r1 < 1
    t2 = (a / B * r0**2, A / b * r1**2)
    v2 = (3*b / A**3 * (1-hi*r1)**(2*p), 3*B / a**3 * (1-lo*r0)**(2*p))
    return (1-hi, 1-lo), t2, v2


def sqrt_box(t2):
    def lower(x):
        k = 10**20
        return Q(isqrt((x.numerator*k*k)//x.denominator), k)
    return lower(t2[0]), lower(t2[1]) + Q(1, 10**20)


def show(name, pair):
    k = 10**12
    lo, hi = pair
    assert 0 <= lo <= hi < 1
    print(f"{name:19}  [{lo*k//1:012d}, {-((-hi*k)//1):012d}] * 10^(-12)")


if __name__ == "__main__":
    show("t0", sqrt_box((Q(27,64),)*2))
    for n in (6, 10):
        radii, t2, eq = enclose(n-1, True)
        assert eq[0] <= 1 <= eq[1]
        _, ref, v2 = enclose(n-1, False)
        assert ref[0] <= Q(27,64) <= ref[1]
        low, high = sqrt_box(v2)
        print("dimension", n)
        show("end/central radius", radii)
        show("switch offset", sqrt_box(t2))
        show("relative drop at t0", (1-high, 1-low))
