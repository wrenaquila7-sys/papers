"""Check exact tiling and compare it with an independent replay of all cell tests."""
import argparse
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Table 1 and Table 3, transcribed independently of the grid constructors.
STARTS = (
    (8, 590), (9, 575), (10, 560), (11, 550), (12, 545), (13, 535),
    (14, 530), (15, 525), (16, 520), (17, 515), (19, 510), (21, 505),
    (23, 500), (26, 495), (36, 490), (42, 485), (49, 480), (60, 475),
    (74, 470), (94, 465), (126, 460), (176, 455), (259, 450), (398, 445)
)
GROUPS = {
    "low": (8, 39, 470, ("certified-low.log",)),
    "high": (40, 499, 2480, ("certified-high.log",)),
    "below": (8, 499, 5783, ("q1.log", "q2.log", "q3.log", "q4.log")),
}
HEADER = "group\td\ta\th\t100c\t100b"


def limits(group, d):
    if group == "below":
        return F(next(q for i, q in reversed(STARTS) if i <= d), 100), 6
    if group == "low":
        return 6, 2*d + 2
    return 6, next(q for end, q in ((59, 40), (99, 20), (149, 10), (499, 8))
                   if d <= end)


def parse(row):
    group, d, a, h, c, b = row
    return group, int(d), F(a), F(h), int(c), int(b)


def check(rows):
    i = 0
    for group, (first, last, count, _) in GROUPS.items():
        start = i
        for d in range(first, last + 1):
            x, end = limits(group, d)
            assert F(4*d, d-1) < x < end
            while x < end:
                assert i < len(rows), ("missing", group, d, x)
                g, j, a, h, c, b = rows[i]
                assert (group, d, x) == (g, j, a), (group, d, x, rows[i])
                assert a < h <= end and not a < 5 < h
                assert 0 <= c < 100 and b % 2 == 0
                if group == "below":
                    assert 46 <= b <= (83 if d <= 47 else 70)
                else:
                    assert 10 <= b <= 94
                x = h
                i += 1
            assert x == end
        assert i - start == count
    assert i == len(rows) == 8733


def witness():
    with Path(__file__).with_name("cells.tsv").open(encoding="ascii") as data:
        assert next(data).rstrip("\n") == HEADER
        rows = [parse(line.rstrip("\n").split("\t")) for line in data]
    check(rows)
    # The second cell in each group is internal to the first dimension.
    offset = 0
    for group, (_, _, n, _) in GROUPS.items():
        i = offset + 1
        assert rows[i-1][:2] == rows[i][:2] == rows[i+1][:2]
        try:
            check(rows[:i] + rows[i+1:])
        except AssertionError:
            print("Rejected gap in", group, *rows[i][1:4])
        else:
            raise AssertionError("A deleted interval went undetected")
        offset += n
    print("TILING PASS 470 + 2480 + 5783 = 8733")
    return rows


def replay(directory):
    rows = []
    for group, (first, last, _, names) in GROUPS.items():
        pending = first
        margins = []
        ratios = []
        for name in names:
            with (directory / name).open(encoding="ascii") as log:
                for line in log:
                    tag, d, *fields = line.split()
                    assert int(d) == pending <= last, (name, line)
                    if tag == "END":
                        pending += 1
                    elif tag == "PASS":
                        row = parse([group, d] + fields[:4])
                        rows.append(row)
                        # Diagnostics only. The drivers already compared Arb enclosures.
                        values = list(map(Decimal, fields[4:]))
                        assert all(x.is_finite() for x in values)
                        _, _, _, cost, beta, margin, ratio, *_ = values
                        assert 0 <= cost < beta < 1 and margin > 0 and 0 <= ratio < 1
                        margins.append((margin, row[1:4]))
                        ratios.append(ratio)
                    else:
                        assert tag in ("BUILD", "GRID"), (name, line)
        assert pending == last+1
        value, where = min(margins)
        print(group, len(margins), "min margin", value, "at", *where,
              "max local quotient", max(ratios))
    check(rows)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--tiling", action="store_true", help="check cells.tsv only")
    mode.add_argument("--logs", type=Path, help="directory with six fresh driver logs")
    args = parser.parse_args()
    exact = witness()
    if args.logs is not None:
        fresh = replay(args.logs)
        for n, (a, b) in enumerate(zip(exact, fresh), 1):
            assert a == b, (n, a, b)
        print("SUCCESS 8733 regenerated cells match cells.tsv")

