"""Replay the eight polynomial certificates with Python 3.8+ integers."""
import json
from itertools import combinations
from math import comb
from pathlib import Path


def residuals(k, pol, x):
    n = 2 * k + x
    indices = range(k + 1)
    values = [sum(a * x**j for j, a in enumerate(p)) for p in pol]
    d = values[0]
    L = [[0] * (k + 1) for c in indices]
    for (c, b), value in zip(combinations(range(1, k + 1), 2), values[1:]):
        L[c][b], L[b][c] = value, -value

    def V(c, i, b):
        return sum((-1)**r * comb(i, r) * comb(n - k - c + i, r)
                   * comb(k - i, b - r) for r in range(min(i, b) + 1))

    for c in range(1, k + 1):
        L[c][0] = d * (c == k) - sum(L[c][b] * V(c, c, b) for b in indices)
        L[0][c] = -L[c][0]

    yield d
    for c in indices:
        for i in indices:
            yield (d * ((c == 0) - (c == i == k))
                   + sum(L[c][b] * V(c, i, b) for b in indices))


def verify(k):
    data = json.loads(Path(__file__).with_name(f"cut{k}.json").read_text("ascii"))
    pol = data["pol"]
    if (data["k"] != k or data["start"] != 2 * k or len(pol) != 1 + comb(k, 2)
            or not all(type(p) is list and p and all(type(a) is int for a in p)
                       for p in pol)):
        raise ValueError(f"Invalid certificate for k={k}")

    # The first column is d. Columns 1 through k+1 are the row c=0.
    degree = max(map(len, pol)) - 1 + 2 * k
    table = [list(residuals(k, pol, x)) for x in range(degree + 1)]
    if table[0][0] <= 0 or min(table[0][2:k + 2]) <= 0:
        raise ValueError(f"Missing strict inequality at x=0 for k={k}")
    for order in range(degree + 1):
        # First row of this table gives the coefficients of binom(x, order).
        for column, value in enumerate(table[0]):
            if value < 0:
                raise ValueError((k, order, column, value))
        table = [[b - a for a, b in zip(row, next_row)]
                 for row, next_row in zip(table, table[1:])]
    print(f"k={k}  degree bound {degree}  verified for all integers n >= {2*k}")


if __name__ == "__main__":
    for cut in range(2, 10):
        verify(cut)
