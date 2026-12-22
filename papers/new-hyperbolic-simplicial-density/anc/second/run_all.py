#!/usr/bin/env python3
"""Part A: certificates for 4 <= d <= D0.   usage: run_all.py dmin dmax [K]   (default K by dimension)"""
import sys, json, time
from fractions import Fraction
from pathlib import Path
if __name__ == "__main__" and len(sys.argv) not in (3, 4):
    raise SystemExit("usage: python3 run_all.py dmin dmax [K]")
if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from mcert import moments, P, ONE
from cert import Cert
if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")

def K_of(d):
    return {4: 2048, 5: 512, 6: 256, 7: 128, 8: 128}.get(d, 96)

if __name__ == "__main__":
    dmin, dmax = int(sys.argv[1]), int(sys.argv[2])
    Kforce = int(sys.argv[3]) if len(sys.argv) > 3 else None
    out = {}
    shared = {}
    for d in range(dmin, dmax + 1):
        K = Kforce or K_of(d)
        t0 = time.time()
        if K not in shared or max(shared[K].keys()) < d:
            # moments for all j up to the largest dimension using this K
            top = max(dd for dd in range(d, dmax + 1) if (Kforce or K_of(dd)) == K)
            shared[K] = moments(top, K + 2)
        C = Cert(d, K, mom=shared[K])
        steps = C.grid(verbose=False)
        end, worst = C.verify(steps, min_gap=Fraction(3, 50))
        assert end == 1
        g1, _ = C.G_upper(Fraction(1))
        s0, parts = C.lower_sum(Fraction(0))
        out[d] = {"K": K, "P": P, "steps": [{"x0": s["x0"], "x1": s["x1"]} for s in steps],
                  "diagnostics": {"min_gap": worst, "G1_upper": g1 / ONE, "T123_0_lower": s0 / ONE, "steps": steps,
                                  "tailB": C.tailB.hi / ONE, "tailB_cands": C.tailB_cands}}
        scale = 10 ** 5
        low = s0 * scale // ONE
        high = -((-g1 * scale) // ONE)
        print("d=%2d K=%4d steps=%2d min gap ~ %.5f  S(0) >= %d.%05d  G(1) <= %d.%05d  tailB' ~ %.3g  (%.1fs)" %
              (d, K, len(steps), worst, *divmod(low, scale), *divmod(high, scale),
               C.tailB.hi / ONE, time.time() - t0), flush=True)
        with open("certificate_d%d_%d.json" % (dmin, dmax), "w") as f:
            json.dump(out, f, indent=1)
            f.write("\n")
