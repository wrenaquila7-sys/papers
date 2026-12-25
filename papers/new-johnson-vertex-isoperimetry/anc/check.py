"""Finite values quoted in "Sharp asymptotics for vertex isoperimetry in Johnson graphs" (W. Aquila, December 2026).

Standard library only. Run:  python3 -I check.py
Every check is an assertion, and the program ends with the line PASS. Parts 1 and 2 are exact. Part 3 uses floating-point
values of the Gaussian profile I(a) and is marked FLOAT. No proof in the paper depends on this program.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, log, sqrt
from statistics import NormalDist


def part1():
    """Introduction: in J(12,6), every initial segment of size 28 of the order of Section 1 has at least 253 closed
    neighbours, whichever way the remaining ties are broken, and the 6-subsets of an 8-set have 252."""
    n, r = 12, 6
    vertices = list(combinations(range(n), r))
    index = {v: i for i, v in enumerate(vertices)}
    closed = []
    for v in vertices:
        members = set(v)
        mask = 1 << index[v]
        for i in v:
            for j in range(n):
                if j not in members:
                    mask |= 1 << index[tuple(sorted((members - {i}) | {j}))]
        closed.append(mask)
    half = lambda v: sum(1 for x in v if x < n // 2)
    quarter = lambda v: sum(1 for x in v if x < n // 4)
    top = [i for i, v in enumerate(vertices) if half(v) == 6]
    level5 = [i for i, v in enumerate(vertices) if half(v) == 5]
    low = [i for i in level5 if quarter(vertices[i]) == 2]
    high = [i for i in level5 if quarter(vertices[i]) == 3]
    assert (len(top), len(low), len(high)) == (1, 18, 18)
    # A segment of size 28 is the top level, the 18 sets of level 5 with quarter count 2, and any 9 of the other 18.
    base = 0
    for i in top + low:
        base |= closed[i]
    sizes = set()
    count = 0
    for choice in combinations(high, 9):
        mask = base
        for i in choice:
            mask |= closed[i]
        sizes.add(bin(mask).count("1"))
        count += 1
    ball = 0
    for v in combinations(range(8), 6):
        ball |= closed[index[v]]
    eriksson = bin(ball).count("1")
    assert count == 48620 and min(sizes) == 253 and max(sizes) == 262 and eriksson == 252
    print("J(12,6), size 28: segments of the order", count, "closed neighbourhoods from", min(sizes), "to", max(sizes),
          "six-subsets of an eight-set", eriksson)


def fm_term(n, k, q):
    return (q * comb(n - q, k - 1) + q * sum(comb((k - i) * q, k - i) for i in range(2, k + 1))
            - sum(comb((k - i - 1) * q + 1, k - i) for i in range(1, k)))


def fm_theorem4(n, k):
    """The upper bound of Theorem 4 of Fabila-Monroy, Gomez-Galicia, Hernandez-Cruz and Trujillo-Negrete (arXiv:2402.17962v3)."""
    return max(fm_term(n, k, (n + 1) // k), fm_term(n, k, -(-n // k))) - 1


def two_level_width(n, k):
    """Width of the path decomposition whose bags are two consecutive levels of the half count."""
    h = n // 2
    levels = [comb(h, i) * comb(n - h, k - i) for i in range(k + 1)]
    assert sum(levels) == comb(n, k)
    return max(levels[i] + levels[i + 1] for i in range(k)) - 1


def part2():
    """Remark on Conjecture 21 of the paper cited in fm_theorem4."""
    # Control: for k = 2 the expression equals the exact treewidth of J(n,2) (Theorem 3 of the same paper).
    for n in range(4, 61):
        exact = (n // 2) * (n // 2 - 1) + n - 2 if n % 2 == 0 else ((n - 1) // 2) ** 2 + n - 2
        assert fm_theorem4(n, 2) == exact
    # The simplified form of the expression when k divides n.
    simplified = 0
    for k in range(2, 13):
        for q in range(1, 13):
            n = k * q
            if k > n - 2:
                continue
            value = q * comb(n - q, k - 1) + sum(Fraction((q - 1) * comb(i * q, i), i + 1) for i in range(k - 1)) - 1
            assert value == fm_theorem4(n, k) and value >= q * comb(n - q, k - 1) - 1
            simplified += 1
    assert fm_theorem4(8, 4) == 43
    assert simplified == 121
    print("Theorem 4 expression: k = 2 control for n = 4..60, simplified form on", simplified, "pairs, value 43 at J(8,4)")
    # The bag indexed by X = {q, n-k+2, ..., n-1} contains all k-sets with exactly one element in [q].
    bags = 0
    for n, k in [(8, 4), (9, 3), (10, 5), (12, 4), (12, 6), (15, 5)]:
        for q in range(1, n - k + 2):
            index = (q,) + tuple(range(n - k + 2, n))
            found = total_in_bag = 0
            for a in combinations(range(1, n + 1), k):
                total_in_bag += a[:-1] <= index <= a[1:]
                if sum(1 for x in a if x <= q) == 1:
                    assert a[:-1] <= index <= a[1:]
                    found += 1
            assert found == q * comb(n - q, k - 1)
            assert total_in_bag == found + (q - 1) * (k - 1)
            bags += 1
    assert bags == 45
    print("lexicographic bags checked", bags)
    quoted = {(28, 14): (20796632, 21091711, 20801213), (40, 20): (62345341135, 71346571456, 70690527619)}
    for (n, k), (two, bound, bag) in quoted.items():
        q = n // k
        assert (two_level_width(n, k), fm_theorem4(n, k),
                q * comb(n - q, k - 1) + (q - 1) * (k - 1)) == (two, bound, bag)
        assert two < bag - 1 <= bound
        print("J(%d,%d): two-level width %d, Theorem 4 expression %d, bag %d" % (n, k, two, bound, bag))
    # Limits at fixed k: twice the largest symmetric binomial probability with k+1 trials against (1-1/k)^(k-1).
    pair = lambda k: Fraction(comb(k + 1, (k + 1) // 2), 2 ** k)
    assert pair(16) == pair(17) == Fraction(24310, 65536) and pair(18) == Fraction(92378, 262144)
    assert pair(16) < Fraction(371, 1000) and pair(18) < Fraction(353, 1000)
    assert Fraction(15, 16) ** 15 > Fraction(16, 17) ** 16 > Fraction(379, 1000)
    assert all(pair(k + 1) <= pair(k) for k in range(2, 400))
    assert all(pair(k) < Fraction(k - 1, k) ** (k - 1) for k in range(16, 400))
    assert pair(15) > Fraction(14, 15) ** 14
    assert Fraction(353, 1000) < Fraction(36787, 100000)  # 0.36787 < 1/e < (1-1/k)^(k-1)
    print("fixed rank: pair limit below (1-1/k)^(k-1) for k = 16..399, not for k = 15")


def part3():
    """Remark on the rate: half thresholds {Y >= k} on J(20000,10000). The boundary is the level k-1."""
    n, r = 20000, 10000
    h = n // 2
    total = comb(n, r)
    levels = [comb(h, i) * comb(n - h, r - i) for i in range(r + 1)]
    upper = [0] * (r + 2)
    for i in range(r, -1, -1):
        upper[i] = upper[i + 1] + levels[i]
    assert upper[0] == total
    s = sqrt(r * (n - r) / n)
    normal = NormalDist()
    found = []
    for target in (1e-3, 1e-2):
        k = next(k for k in range(r // 2, r + 1) if -log(Fraction(upper[k], total)) / r > target)
        rho = float(Fraction(upper[k], total))
        z = -normal.inv_cdf(rho)
        found.append(("small", k, s * float(Fraction(levels[k - 1], total)) / (2 * normal.pdf(z)), z / s))
        k = next(k for k in range(r // 2, 0, -1) if -log(Fraction(total - upper[k], total)) / r > target)
        rho = float(Fraction(total - upper[k], total))
        z = -normal.inv_cdf(rho)
        found.append(("large", k, s * float(Fraction(levels[k - 1], total)) / (2 * normal.pdf(z)), z / s))
    for side, k, ratio, deviation in found:
        print("FLOAT J(20000,10000) threshold at level %d (%s density): ratio %.3f, Phi^-1(1-rho)/s = %.3f"
              % (k, side, ratio, deviation))
    assert [x[1] for x in found] == [5139, 4862, 5492, 4509]
    assert ["%.3f" % x[2] for x in found] == ["1.058", "0.947", "1.229", "0.828"]
    assert ["%.3f" % x[3] for x in found] == ["0.055", "0.055", "0.197", "0.197"]


if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("PASS")
