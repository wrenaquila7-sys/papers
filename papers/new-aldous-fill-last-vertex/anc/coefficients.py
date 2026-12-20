"""Coefficients of the occupation density after removing its exponential."""

from collections import Counter
from pathlib import Path
from math import factorial, prod


DEGREE = 12
FACT = tuple(map(factorial, range(DEGREE + 1)))


def paths(n, start):
    """Group trails by the powers in the holding-time simplex volumes."""
    counts = Counter()
    departures = [0] * n

    def walk(i, left, missing):
        if i == missing == 0:
            power = (departures[0],) + tuple(d - 1 for d in departures[1:])
            counts[power] += 1
        if not left or left < missing or left < min(i, n - i):
            return
        missing -= int(i != 0 and departures[i] == 0)
        departures[i] += 1
        walk((i + 1) % n, left - 1, missing)
        walk((i - 1) % n, left - 1, missing)
        departures[i] -= 1

    walk(start, DEGREE + n - 1, n - 1)
    return counts


def currents(n, start):
    """Expand the square-root prefactor times the product of Bessel series.

    Multiply each coefficient by the factorials of its exponents. This
    restores the integer path counts after summing the contributions.
    Use DEGREE! as a common denominator for the edge factorials.
    """
    counts = Counter()
    common = FACT[DEGREE]
    for cut in range(n):
        for current in range(-DEGREE - 2, DEGREE + 3):
            order = [abs(current + (i >= start) + (i < cut) - (i > cut))
                     for i in range(n)]
            if sum(order) > DEGREE:
                continue
            twice = [order[i - 1] + order[i] + (i == start) + (i == 0)
                     - (i == cut) - (i == (cut + 1) % n) for i in range(n)]
            assert all(v >= 0 and v % 2 == 0 for v in twice)
            powers = [v // 2 for v in twice]

            def expand(i, remaining, denominator):
                if i == n:
                    assert common % denominator == 0
                    counts[tuple(powers)] += common // denominator
                    return
                other = (i + 1) % n
                for r in range(remaining + 1):
                    powers[i] += r
                    powers[other] += r
                    expand(i + 1, remaining - r,
                           denominator * FACT[r] * FACT[r + order[i]])
                    powers[i] -= r
                    powers[other] -= r

            expand(0, (DEGREE - sum(order)) // 2, 1)

    for power, value in counts.items():
        count, remainder = divmod(value * prod(FACT[p] for p in power), common)
        assert remainder == 0
        counts[power] = count
    return counts


def main():
    source = (Path(__file__).resolve().parents[1] / "main.tex").read_text(
        encoding="ascii")
    source = "".join(source.split()).replace(r"\,", "")
    rows = ["Trails", "Coefficients"]
    paths_total = terms_total = 0
    print("N  paths  nonzero coefficients (all starts)")
    for n in range(3, 10):
        size = terms = 0
        for start in range(n):
            direct = paths(n, start)
            assert direct == currents(n, start), (n, start)
            size += sum(direct.values())
            terms += len(direct)
        rows[0] += f"&{size}"
        rows[1] += f"&{terms}"
        print(n, size, terms)
        paths_total += size
        terms_total += terms
    assert all(row in source for row in rows)
    assert (paths_total, terms_total) == (1409722, 88204)
    print("Total", paths_total, terms_total)


if __name__ == "__main__":
    main()
