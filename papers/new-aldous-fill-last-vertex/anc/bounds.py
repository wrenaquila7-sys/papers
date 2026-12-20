"""Rational inequalities for the arc of length 1/5."""

from fractions import Fraction as Q
from math import factorial


def integral_bound():
    # Write each Gaussian moment as a coefficient of sqrt(pi) or of 1.
    # The polynomial coefficient of x**i contributes to its parity class.
    p = (Q(1), -Q(7, 10), Q(1, 5))
    lower = [Q(0)] * 6
    for i, x in enumerate(p):
        lower[i] += 2 * x
        for j, y in enumerate(p):
            lower[i + j] -= x * y
            lower[i + j + 1] -= x * y
    moments = [Q(1, 2), Q(1, 2)]
    for i in range(2, 6):
        moments.append((i - 1) * moments[i - 2] / 2)
    result = [Q(8), Q(-8)]
    for i, x in enumerate(lower):
        result[i % 2] -= 8 * x * moments[i]
    assert result == [Q(73, 50), -Q(31, 25)]
    assert Q(22, 7) < Q(1773, 1000) ** 2
    return result[0] * Q(1773, 1000) + result[1]


def main():
    # Use 3.14 < pi < 22/7. The omitted sinh series has ratio <= 1/1000.
    pi_low = Q(314, 100)
    assert sum(pi_low ** (2 * j) / factorial(j) for j in range(17)) > 10000
    series = sum(Q(1, 16 ** j * factorial(2 * j + 1)) for j in range(4))
    series += Q(1000, 999 * 16 ** 4 * factorial(9))
    assert series < Q(10105, 10000)
    factor = Q(1011, 1000)
    assert series * (1 + Q(2, 9999)) < factor
    assert integral_bound() < Q(135, 100)
    mean_square = Q(551, 1000)
    assert (mean_square - Q(8, 25)) ** 2 > (
        4 * (Q(2, 3) - Q(1, 50)) ** 2 / (10 * pi_low))
    square = factor ** 2 * Q(135, 100) * mean_square
    assert square < Q(7, 8) ** 2
    print("E[A] <", integral_bound(), "< 1.35")
    print("Squared mean density on the arc <", square, "< (7/8)^2")
    print("Arc mass < 7/40 and total variation liminf > 1/40")


if __name__ == "__main__":
    main()
