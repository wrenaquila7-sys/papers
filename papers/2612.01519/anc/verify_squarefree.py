"""Two exact finite certificates for Sun's practical plus squarefree question."""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt, prod

SMALL_ROOT = 4096
LARGE_ROOT = 1_000_000


def prime_flags(bound):
    flags = bytearray(b"\1") * (bound + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound - p*p)//p + 1)
    return flags


def practical(n):
    """Stewart's prime criterion, with factors taken in their natural order."""
    remaining, sigma, p = n, 1, 2
    while p*p <= remaining:
        if remaining % p == 0:
            if p > sigma + 1:
                return False
            power = 1
            while remaining % p == 0:
                remaining //= p
                power *= p
            sigma *= (power*p - 1)//(p - 1)
        p += 1
    return remaining == 1 or remaining <= sigma + 1


def small_certificate():
    bound = SMALL_ROOT**2 - 1
    assert isqrt(bound) == 4095
    flags = bytearray(b"\1") * (bound + 1)
    flags[0] = 0
    for k in range(2, isqrt(bound) + 1):
        square = k*k
        flags[square::square] = bytes(bound//square)
    assert all(bool(flags[n]) == all(n % (k*k) for k in range(2, isqrt(n)+1))
               for n in range(1, 500))
    squarefree = int.from_bytes(flags, "little")
    target = int.from_bytes(b"\0\0" + b"\1"*(bound - 1), "little")
    uncovered = target
    shifts = []
    for a in range(1, 67):
        if practical(a):
            uncovered &= ~(squarefree << (8*a))
            shifts.append(a)
    assert not uncovered and len(shifts) == 22
    print(f"All {bound-1} integers 2 through {bound} covered by {len(shifts)} practical shifts.")
    print("Shifts:", " ".join(map(str, shifts)))


def moduli(primes):
    """A finite prefix of the ladder used in the analytic proof."""
    choices = {}
    seed = 6
    factors = (2, 3)
    while seed <= 2*LARGE_ROOT:
        choices[seed] = factors
        next_prime = 11 if seed == 6 else primes[bisect_right(primes, seed)]
        for p in primes:
            if p > next_prime or seed*p > 2*LARGE_ROOT:
                break
            if p >= 5 and p not in factors:
                choices[seed*p] = factors + (p,)
        seed *= next_prime
        factors += (next_prime,)
    for d, factors in choices.items():
        assert d == prod(factors) and len(set(factors)) == len(factors)
        assert d % 6 == 0 and practical(d)
    return choices


def middle_certificate():
    primes = [p for p, flag in enumerate(prime_flags(2*LARGE_ROOT + 100)) if flag]
    choices = moduli(primes)
    constants = []
    for d, factors in sorted(choices.items()):
        phi = prod(p - 1 for p in factors)
        assert 919*phi - 25*d > 0
        # (919/1000)*phi(d)/d - 1/40 over denominator 1000*d.
        constants.append((d, 919*phi - 25*d, 1000*d, 7*(2**len(factors))))
    low = SMALL_ROOT
    blocks = 0
    smallest = None
    worst = None
    while low < LARGE_ROOT:
        high = min(LARGE_ROOT-1, low + max(1, low//100))
        prime_count = bisect_right(primes, high)
        # The numerical comparison is an integer underestimate, independent of N in the block.
        best, winner = max(
            ((a * min(2*d, (low*low-1)//d))//b - loss - prime_count, d)
            for d, a, b, loss in constants)
        if smallest is None or best < smallest:
            smallest, worst = best, (low, high, winner)
        assert best > 0, (low, high, best)
        blocks += 1
        low = high+1
    assert blocks == 552 and len(choices) == 103
    assert (smallest, worst) == (200, (16168, 16329, 4422))
    print(f"Roots {SMALL_ROOT} through {LARGE_ROOT-1}: {blocks} covering blocks, {len(choices)} moduli.")
    print(f"Minimum certified number of witnesses {smallest} at root block {worst[:2]}, d={worst[2]}.")
    assert sum(Fraction(1,p*p) for p in (5,7,11,13,17,19)) < Fraction(81,1000)
    assert Fraction(1,3)*Fraction(4,5)*Fraction(10,11)*Fraction(64,65) > Fraction(23,100)
    assert Fraction(919,1000)*Fraction(23,100) - Fraction(1,40) > Fraction(186,1000)
    print("Small-square sums and the uniform totient and survival coefficients pass exact rational checks.")


if __name__ == "__main__":
    small_certificate()
    middle_certificate()
