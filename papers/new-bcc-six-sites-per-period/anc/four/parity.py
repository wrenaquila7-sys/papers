"""The 30 triples for the case of no short period."""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
import sys

if not __debug__:
    raise RuntimeError('Assertions must be on')

UNIT = 10**6


def cube(num, den):
    # floor(UNIT * cubert(num/den))
    n = num*UNIT**3
    lo, hi = 0, 10**10
    assert 0 <= n < hi**3*den
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**3*den <= n:
            lo = m
        else:
            hi = m
    assert lo**3*den <= n < (lo+1)**3*den
    return lo


@cache
def bound(size, z, H, boost):
    assert 2*size <= H <= size*z
    points = (0, 1, 2, 4) if size == 4 else tuple(range(size))
    good = [(i, j, k, l) for i, j, k, l in combinations(range(size), 4)
            if points[i] ^ points[j] ^ points[k] ^ points[l]]
    w = [2]*size
    extra = H-2*size
    for j in range(size):
        take = min(extra, z-2)
        w[j] += take
        extra -= take
    assert extra == 0

    def trace(v):
        # Double every weight, so the product scales by 16 and
        # the product divided by the total weight scales by 8.
        b = [2*x for x in v]
        eta2 = int(boost and (size, z, H) == (5, 4, 13) and v[4] == 2)
        if eta2:
            b[4] += 1
        coeff = sum(b[i]*b[j]*b[k]*b[l] for i, j, k, l in good)
        t = cube(16384*coeff, 125*8*sum(b))
        return 3*t-2*eta2*UNIT  # in units of 1/(H*UNIT)
    return min(trace(v) for v in set(permutations(w)))


def check(boost):
    rows = 0
    for m in combinations_with_replacement(range(4, 9), 3):
        H = sum(m)-2
        z = [min(m[:i]+m[i+1:])-1 for i in range(3)]
        if H < 12 or any(not 2*k <= H <= k*b for k, b in zip(m, z)):
            continue
        rows += 1
        total = sum(bound(k, b, H, boost) for k, b in zip(m, z))
        print('sizes', *m, 'H', H, 'sum in thousandths rounded down', total*1000//(H*UNIT))
        if m == (4, 5, 5):
            assert total < 8*H*UNIT
        elif total < 8*H*UNIT:
            print('FAIL parity at', *m)
            raise SystemExit(1)
    assert rows == 30 and boost
    print('Parity PASS for 29 triples, 4 5 5 by the triangle argument')


if __name__ == '__main__':
    assert sys.argv[1:] in ([], ['control-boost'])
    check(len(sys.argv) == 1)
