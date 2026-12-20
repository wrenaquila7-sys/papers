"""Exact arithmetic for the three exceptional rows of Appendix A."""

import json
from fractions import Fraction
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def entry(d, k, i, j):
    t, u = sorted((i, j))
    return max(0, t * (d + 1 - u) - k)


def replay(row):
    d, k = row["d"], row["k"]
    key = (d, k)
    columns = row["columns"]
    weights = [Fraction(value) for value in row["weights"]]
    require(len(columns) == len(weights), (key, "weight count"))
    require(sorted(set(columns)) == columns, (key, "columns"))
    require(all(1 <= j < d for j in columns), (key, "offset"))
    require(all(value > 0 for value in weights), (key, "positivity"))

    w0 = Fraction(1, k)
    require(k * w0 == 1, (key, "offset zero"))
    product = [
        sum(entry(d, k, i, j) * w for j, w in zip(columns, weights))
        for i in range(1, d)
    ]
    require(product == list(map(Fraction, row["product"])), (key, "product"))
    require(min(product) >= 1, (key, "dual bound"))
    cost = w0 + sum(weights)
    require(cost == Fraction(row["total"]), (key, "total"))
    require(cost <= Fraction(d, d - 1), (key, "minimum degree"))
    if d % 2 == 0 and k % 2 == 0:
        require(cost <= 1, (key, "even regular degree"))
    print("d = {}, k = {}, product = ({}), total = {}".format(
        d, k, ", ".join(map(str, product)), cost
    ))


def main():
    data = Path(__file__).resolve().with_name("cut_weights.json")
    rows = json.loads(data.read_text(encoding="ascii"))
    expected = [(d, k) for d in range(3, 7) for k in range(3, d - 1)]
    require([(r["d"], r["k"]) for r in rows] == expected, "case list")
    for row in rows:
        replay(row)


if __name__ == "__main__":
    main()
