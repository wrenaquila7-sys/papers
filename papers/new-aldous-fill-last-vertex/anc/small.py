"""Last columns for two labels and for the common occupation level N/2."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from math import comb, factorial, lcm, prod


def solve(matrix):
    """Solve a nonsingular augmented system by rational row operations."""
    a = [list(map(Q, row)) for row in matrix]
    for j in range(len(a)):
        pivot = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                a[i] = [x - row[j] * y for x, y in zip(row, a[j])]
    return [row[-1] for row in a]


def graph(n, m):
    """Entry x is the chance of finishing in column 0 from column x."""
    total = [Q(0)] * n
    for s in product(range(m + 1), repeat=n):
        if not s[0]:
            continue
        # First selected vertex lies in column 0.
        matrix = []
        for i in range(n):
            row = [0] * (n + 1)
            row[i] = 2 * m
            row[(i - 1) % n] = row[(i + 1) % n] = s[i] - m
            row[-1] = 2 * s[i] if i == 0 else 0
            matrix.append(row)
        weight = (-1) ** (sum(s) - 1) * prod(comb(m, a) for a in s)
        for i, value in enumerate(solve(matrix)):
            total[i] += weight * value
    assert sum(total) == 1 and min(total) >= 0
    assert total[1:] == total[:0:-1]
    return total


def compositions(k, n):
    if n == 1:
        yield (k,)
    else:
        for i in range(k + 1):
            for tail in compositions(k - i, n - 1):
                yield (i,) + tail


def scaled_values(r, previous, scale, unit):
    """Return scale**sum(r) times g_x(r), for every x.

    At active sites use one step, then interpolate across inactive sites.
    The scale is twice a common multiple of all possible nontrivial gaps.
    """
    n = len(r)
    if r[0] == 0:
        return (0,) * n
    if r[0] == sum(r):
        return (unit,) * n
    values = [0] * n
    for i, a in enumerate(r):
        if a:
            lower = previous[r[:i] + (a - 1,) + r[i + 1:]]
            values[i] = (scale // 2) * (lower[i - 1] + lower[(i + 1) % n])
    left = 0
    for right in range(1, n + 1):
        if r[right % n]:
            gap = right - left
            if gap > 1:
                step, rem = divmod(values[right % n] - values[left], gap)
                assert rem == 0
                for i in range(left + 1, right):
                    values[i] = values[left] + (i - left) * step
            left = right
    return tuple(values)


def common(n, cutoff=56):
    """Rational bounds on N p_N(x) at a = 1/2. Omit total excess > cutoff."""
    scale = 2 * lcm(*range(1, n))
    fac = [factorial(j) for j in range(cutoff + 2)]
    previous = {}
    sums = [Q(0)] * n
    normalizer = Q(0)
    for visits in range(1, n + cutoff + 1):
        unit = scale ** visits
        layer = {}
        partial = [0] * n
        k = visits - n
        for r in compositions(visits, n):
            values = scaled_values(r, previous, scale, unit)
            layer[r] = values
            if min(r):
                multinomial = fac[k] // prod(fac[a - 1] for a in r)
                for i, v in enumerate(values):
                    partial[i] += multinomial * v
        previous = layer
        if k >= 0:
            assert sum(partial) == n ** k * unit
            normalizer += Q(n ** (2 * k), fac[k])
            for i in range(n):
                sums[i] += Q(n ** k * partial[i], fac[k] * unit)
    # Bound the rest of exp(n**2) by a geometric series.
    ratio = Q(n * n, cutoff + 2)
    assert ratio < 1
    tail = Q(n ** (2 * (cutoff + 1)), fac[cutoff + 1]) / (1 - ratio)
    assert sum(sums) == normalizer and sums[1:] == sums[:0:-1]
    assert n * tail / normalizer < Q(1, 10 ** 14)
    return [(n * v / (normalizer + tail), n * (v + tail) / (normalizer + tail))
            for v in sums]


def decimal(bounds, places=12):
    """All numbers in this interval round to the same displayed value."""
    lo, hi = bounds
    scale = 10 ** places
    a = round(scale * lo)
    assert abs(scale * lo - a) < Q(1, 2) and abs(scale * hi - a) < Q(1, 2)
    return f"{a // scale}.{a % scale:0{places}d}"


def main():
    source = (Path(__file__).resolve().parents[1] / "main.tex").read_text(
        encoding="ascii")
    source = "".join(source.replace("\\ ", "").split())
    for n in (3, 4, 5):
        probs = graph(n, 2)
        denom = lcm(*(p.denominator for p in probs))
        numerators = [int(p * denom) for p in probs[:n // 2 + 1]]
        vector = "(" + ",".join(map(str, numerators)) + ")"
        result = f"{vector}/{denom}"
        print(f"G({n},2)", result, flush=True)
        if n == 5:
            assert r"\frac{" + vector + "}{" + str(denom) + "}" in source
        else:
            row = [decimal(pair) for pair in common(n)]
            assert row[1:] == row[:0:-1]
            scaled = "(" + ",".join(row[:n // 2 + 1]) + ")"
            print(f"{n} p_{n}", scaled, flush=True)
            assert f"{n}&${result}$&${scaled}$" in source


if __name__ == "__main__":
    main()
