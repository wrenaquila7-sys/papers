"""Check the signed simplex integral coefficients for one marked prime."""
from fractions import Fraction
from math import comb, factorial, prod


def compositions(total):
    if total == 0:
        yield ()
        return
    for first in range(1, total + 1):
        for tail in compositions(total - first):
            yield (first, *tail)


checks = 0
for power in range(1, 13):
    unmarked = Fraction()
    marked = [Fraction() for _ in range(power)]
    for parts in compositions(power):
        length = len(parts)
        sign = (-1) ** length
        unmarked += Fraction(sign * power, factorial(length) * prod(parts))
        if length == 1:
            continue
        first = parts[0]
        rest = power - first
        coefficient = Fraction(
            sign * factorial(power),
            factorial(length - 1) * factorial(first)
            * factorial(rest - 1) * prod(parts[1:]),
        )
        for shift in range(rest):
            marked[first + shift] += coefficient * (-1) ** shift * comb(rest - 1, shift)
    assert unmarked == -int(power == 1)
    expected = [Fraction() for _ in range(power)]
    if power > 1:
        expected[-1] = power
    assert marked == expected
    checks += 1 + len(marked)
    print(f"k={power:2d} unmarked={unmarked} marked leading coefficient={marked[-1]}")
print(f"PASS {checks} exact rational coefficient identities")
