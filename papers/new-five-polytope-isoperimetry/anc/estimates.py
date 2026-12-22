"""Rational bounds for the high-threshold proof. Standard library only."""

from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Enable assertions")


def exp_lower(x):
    assert x >= 0
    return sum(F(x**j, factorial(j)) for j in range(60))


def decay(x):
    return 1 / exp_lower(x)


# Pair and triple estimates, including the 10-site window.
r = F(1, 7)
a = 32
d = F(1, 25)
m = 10
assert a / (2 * (1 + r)) > 7 and a / (2 * (1 + a * d)) > 7
assert d * (1 - d) - F(1, a) > F(1, 160)
assert (1 + r) * (exp_lower(F(a, 8)) - 1) > 40 + 16
det = (1 - r) ** 2 * (1 + 2 * r)
assert F(3, 2) / (1 + 2 * r) - 1 == F(1, 6)
assert (10 * comb(m, 3) * (1 + 2 * r) ** 3 * decay(F(a, 6))) ** 2 < 6 * a * det
assert F(1, 10 * a) < F(1, 160)
assert 2 * (1 - d) ** 2 - 1 > r
assert 4 + comb(10, 2) * d * d < 5
assert 40 * d < 2 - d
# For m>=6 and a>=48 log m, use log m < m, a>32, m^6 > 1+m^2+48m.
assert a < 48
assert 6**4 > F(1, 36) + 1 + F(48, 6)
assert 6**4 > 160 and 6**2 >= 25
assert (1 + 2 * r) ** 6 < 6 * a * det
assert F(1, 6 * a * 6) < F(1, 2)
# Conditional regressions, eps<=d.
C = 2 / (1 - d)
assert C * d * d < F(1, 250)
assert (1 - C * d) > F(9, 10)
# 1/sqrt(1-x) <= 1+x if 0<=x<=1/250.
assert (1 + F(1, 250)) ** 2 * (1 - F(1, 250)) > 1
assert C + (1 + C * d) * C * d < 3
assert 2 * C / (1 - C * d * d) < 5 and 5 * d < 1
assert 2 * d < F(1, 10)
# A density bound when the conditional correlation is below .1.
assert F(81, 100) * a > F(11, 20)
assert F(81, 100) / F(11, 10) > F(7, 10) and 4 * 3**2 * F(9, 10) > 1
# For a>=32, sqrt(a) exp(-.405a) <= exp(-.32a).
assert exp_lower(F(17, 100) * a) > a and F(17, 100) * a > 1
assert F(81, 200) - F(17, 200) == F(8, 25)
assert 2 / d < exp_lower(a * (1 / (4 * d) - 1))
assert 3 * m * decay(F(8, 25) * a) + m * m * decay(F(7, 10) * a) + decay(a) < F(1, m * m)
assert m * decay(F(a, 2)) < F(1, 100)
assert 48 * F(8, 25) > 15 and 48 * F(7, 10) > 33
assert F(3, 6**12) + F(1, 6**29) + F(1, 6**46) < 1
assert F(1, 6**23) < F(1, 100)
assert 7 * (F(99, 100) - d / 6**2) > 6
# Small-threshold integration and comparison at lambda=8U.
# Bound B, the threshold term, the two partners and the eps^2 term.
assert F(1, 2) * (1 + 5 + 4 + 1) < 10
assert 2 * F(22, 7) * 3 < 50
# exp(8 U^2) = m^384, (1+U)^2 <= 4*48*m.
assert 6 ** (384 - 5) > 50 * 10 * 4 * 48
print("PASS large-threshold constants")

# Projection, matching and the powers used in the general range.
assert 1 / (1 + r) * r == F(1, 8)
assert F(32, 8) == 4 and exp_lower(4) > 8
assert F(1, 32) - (1 - F(1, 32)) * (1 - d) < 0
assert F(1, 6**2) < d < r and 2 * d < 1 and 1 - d > d
assert F(1, 2 * 6**2) < 1
assert 2 - d > 1 and F(1, 2) < 2 - d
assert 1 - F(1, 6 * a * 6) > F(1, 2)
assert 6 - F(1, 6 * a * 6) > F(1, 2)
# For 0<=v<=d, v^2/(2(1-v^2)) <= a*v^2/(1-v).
assert F(1, 2) <= a and 1 - d * d > 0
# Conditional variances, density and partners.
assert 1 - 2 * d > 0 and 5 * d * d + d < F(1, 10)
assert 1 - F(1, 250) - F(1, 250) ** 2 > 0
assert F(9, 10) ** 2 == F(81, 100)
assert F(81, 200) == F(9, 10) ** 2 / 2
assert F(81, 100) * a * 2 > F(11, 10)
assert a / (4 * d) > 1
assert 1 - d > d
assert 2 * F(1, 6**2) < 1 and 6**2 > 5
# Matched correlations remain negative. For ordinary pairs |w|<=1/10,
# the bivariate density is at most one.
assert -1 + F(2, 6**2) < 0
assert 4 * 3**2 * (1 - F(1, 10) ** 2) > 1
# At low z bound 3 n z + n^2 + n^2/2 by 5 n^2(1+z).
assert F(3, 6) < 5 and 1 + F(1, 2) < 5
# Variance loss and standardisation on the interval of ordinary pairs.
assert 5 * d * d + d <= 2 * d and d + 5 * d * d < F(1, 10)
assert 1 - d * d - d**4 > 0
# The matched change after normalisation is <= (n^2+5) eps^2.
assert 1 + F(5, 6**2) < 2
assert 4 * d < a and (1 + d) * (1 - d) < 1
assert -1 + 6 - F(1, 2) > 1
assert F(1, 6**2) < F(1, 10) and F(1, 6**2) < 1
# A sharper constant than required for the exponential-moment step.
assert F(22, 7) < 4
# e<3 by summing the first four terms and bounding successive ratios by 1/5.
e_upper = sum(F(1, factorial(j)) for j in range(4)) + F(1, 24) / (1 - F(1, 5))
assert e_upper < 3 and e_upper < 6
assert 8 * 48 > 1 and 1 + F(1, 6) < 2
assert 8**2 // 4 - 8 == 8 and 8 * 48 == 384
assert F(1, 2) * 4 < 10
# Cap lens. nu>=3/2 and 0<delta<1/3.
assert F(3, 2) * (3 - 1) == 3 and F(3, 1) / (1 + F(1, 4)) > 2
assert 1 - 2 * F(1, 3) ** 2 > 0
assert F(1, 3) - (1 - F(1, 3)) / 2 == 0
assert F(5 + 1, 5 - 1) == F(3, 2) and 2 * 5 * 4 == 40
print("PASS remaining scalar inequalities")
