#!/usr/bin/env python3
"""Read the five-wedge example of Section 5 from the integer input files."""
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")
data = Path(__file__).resolve().parent / "data"


def rows(name):
    return [list(map(int, line.split())) for line in
            (data / ("charge." + name)).read_text().splitlines()]


base, extra, threshold = map(rows, ("tab", "extra", "threshold"))
j, row, correction = 15, 1, 1
assert threshold[j] == [36]
a = base[30 + 22*j + row]
b = extra[8*j + correction]
p = {}
for angle in (60, 72, 120):
    i = base[1].index(angle)
    p[angle] = a[i] + b[i]
    print("degree", angle, "base", a[i], "correction", b[i], "total", p[angle])
assert 4*p[60] + p[120] == -713805
assert 5*p[72] == 23090
print("Five flagged wedges, numerators without and with the angle limit:",
      4*p[60] + p[120], 5*p[72])
