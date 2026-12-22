#!/usr/bin/env python3
"""Check the grids in certificate_d4_60.json and the table of the note second_verification.pdf.

For every 4 <= d <= 60 the steps cover [0,1], and on each step
   (lower bound for T1+T2+T3 at the left end) - (upper bound for G at the right end) > 3/50,
in integer interval arithmetic (mcert.py, cert.py). The comparison is between integers. The numbers
printed in the table of the note are then compared with the computed bounds. The program stops with an
error if the grid file or the note differs from the distributed one.
Usage: python3 verify_certificate.py   (no arguments)"""
import json
import re
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys
if __name__ == "__main__" and len(sys.argv) != 1:
    raise SystemExit("usage: python3 verify_certificate.py")
if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from mcert import moments, ONE, ce
from cert import Cert

HERE = Path(__file__).resolve().parent
GRIDS = HERE / "certificate_d4_60.json"
GRIDS_SHA256 = "31a0420bf09831197df73bcc4fb9d45655156fa721ab6c73c33d343f1c0c8617"
NOTE = HERE / "second_verification.tex"
NOTE_SHA256 = "31afae54ac8da22a5020ab34eb7f8733ade0da116bf8af5852880dc9ff7dc56e"

if __name__ == "__main__":
    raw = GRIDS.read_bytes()
    assert sha256(raw).hexdigest() == GRIDS_SHA256, "the grid file differs from the distributed one"
    note = NOTE.read_bytes()
    assert sha256(note).hexdigest() == NOTE_SHA256, "the note differs from the distributed text"
    data = json.loads(raw)
    assert sorted(map(int, data)) == list(range(4, 61)), "the grid file must cover 4..60"
    threshold = ce(3, 50)
    shared = {}
    gap = {}
    g_one = {}
    for d in range(4, 61):
        e = data[str(d)]
        K = e["K"]
        if K not in shared or max(shared[K]) < d:
            top = max(dd for dd in range(d, 61) if data[str(dd)]["K"] == K)
            shared[K] = moments(top, K + 2)
        C = Cert(d, K, mom=shared[K])
        prev = Fraction(0)
        worst = None
        for st in e["steps"]:
            x0, x1 = Fraction(st["x0"]), Fraction(st["x1"])
            assert x0 == prev and x0 < x1 <= 1, (d, st)
            S, _ = C.lower_sum(x0)
            g, _ = C.G_upper(x1)
            assert S - g > threshold, (d, st)
            worst = S - g if worst is None else min(worst, S - g)
            prev = x1
        assert prev == 1, d
        gap[d] = worst
        g_one[d] = C.G_upper(Fraction(1))[0]
        print("d=%2d K=%4d steps=%2d  smallest difference > 0.%05d" % (d, K, len(e["steps"]), worst * 10 ** 5 // ONE),
              flush=True)
    # the table of the note
    rows = 0
    seen = []
    for ln in note.decode("ascii").split("\n"):
        mt = re.match(r"^(\d+)(?:(?:, |--)(\d+))?&(\d+)&(\d+)&(0\.\d{4})&(\d\.\d{4})\\\\$", ln)
        if not mt:
            continue
        rows += 1
        lo = int(mt.group(1))
        hi = int(mt.group(2)) if mt.group(2) else lo
        dims = range(lo, hi + 1)
        seen.extend(dims)
        assert all(data[str(d)]["K"] == int(mt.group(3)) for d in dims), "K in row %d" % lo
        assert all(len(data[str(d)]["steps"]) == int(mt.group(4)) for d in dims), "number of steps in row %d" % lo
        low = min(gap[d] for d in dims) * 10 ** 4 // ONE
        high = -((-max(g_one[d] for d in dims) * 10 ** 4) // ONE)
        assert low == Fraction(mt.group(5)) * 10 ** 4, "smallest difference in row %d" % lo
        assert high == Fraction(mt.group(6)) * 10 ** 4, "bound for G(1) in row %d" % lo
    assert rows == 8 and seen == list(range(4, 61)), "the table of the note must cover 4..60 in eight rows"
    total = sum(len(data[str(d)]["steps"]) for d in range(4, 61))
    print("ALL DIMENSIONS 4..60 VERIFIED: M > 3/50 on [0,1), %d steps in all, the table of the note agrees" % total)
