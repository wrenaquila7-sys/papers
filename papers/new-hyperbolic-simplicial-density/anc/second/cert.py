#!/usr/bin/env python3
"""Grid certificates for margin(x) > 0 on [0,1] (Marshall's conjecture), one dimension at a time.

On [x0, x1] the margin is at least  T1(x0) + T2(x0) + T3(x0) - G(x1)  because each of the four terms is
increasing in x (Lemma 5 of the paper).  This module finds a grid of dyadic rationals and
verifies each step with the integer interval arithmetic of mcert.py.

usage: cert.py d K [xmax_num/xmax_den]      (K = truncation order of all series)
"""
import sys, json, time
from fractions import Fraction
from math import isqrt
from pathlib import Path
if sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from mcert import IV, ONE, P, fl, ce, moments, mom_iv, tail_Bprime_at_one


class Cert:
    def __init__(self, d, K, mom=None):
        assert d >= 4
        self.d = d
        self.n = n = d + 1
        self.K = K
        self.k = Fraction(d - 1, n)
        t0 = time.time()
        if mom is None:
            mom = moments(d, K + 2)
        self.mom = mom
        self.t_mom = time.time() - t0
        # --- A: a_i by the interval recurrence a_i = a_{i-1} (2i-1)/(d+2i)
        a = [IV.q(1)]
        for i in range(1, K + 1):
            a.append(a[-1] * IV.q(2 * i - 1, d + 2 * i))
        self.a = a
        s = IV.q(0)
        for ai in a:
            s = s + ai
        rest = IV.q(d, d - 1) - s                 # encloses sum_{i>K} a_i  (A(1) = d/(d-1))
        assert rest.hi > 0
        self.restA_hi = IV(max(rest.hi, 0), max(rest.hi, 0))
        # --- B: b_i = (n/2)_i/i! E Y_d^i
        coef = IV.q(1)
        b = []
        for i in range(0, K + 1):
            b.append(coef * mom_iv(mom, d, i))
            coef = coef * IV.q(n + 2 * i, 2 * (i + 1))        # (n/2 + i)/(i+1)
        self.b = b
        t1, cands = tail_Bprime_at_one(d, K)
        self.tailB = IV.frac(t1)
        self.tailB_cands = {key: float(v) for key, v in cands.items()}
        # --- L: terms (d/2)_i/i! E Y_{d-1}^i and (d/2+1)_i/i! E Y_{d-1}^{i+1}
        cD = IV.q(1)
        cN = IV.q(1)
        self.tD = []
        self.tN = []
        for i in range(0, K + 1):
            self.tD.append(cD * mom_iv(mom, d - 1, i))
            self.tN.append(cN * mom_iv(mom, d - 1, i + 1))
            cD = cD * IV.q(d + 2 * i, 2 * (i + 1))            # (d/2 + i)/(i+1)
            cN = cN * IV.q(d + 2 + 2 * i, 2 * (i + 1))        # (d/2 + 1 + i)/(i+1)
        # first omitted absolute terms (without the power of c)
        self.tD_next = cD * mom_iv(mom, d - 1, K + 1)
        self.tN_next = cN * mom_iv(mom, d - 1, K + 2)
        # crude tails: E Y_{d-1}^i <= (i+1)!/(d+1)_i
        #   sum_{i>=0} (i+1)(d/2)_i/(d+1)_i = 4(d-1)/(d-2)                      (d > 2)
        #   sum_{i>=0} (i+1)(i+2)(d/2+1)_i/(d+1)_{i+1} = 16(d-1)/((d-2)(d-4))   (d > 4)
        ratio = IV.q(1)
        part = IV.q(0)
        for i in range(0, K + 1):
            part = part + (i + 1) * ratio
            ratio = ratio * IV.q(d + 2 * i, 2 * (d + 1 + i))
        cr = IV.q(4 * (d - 1), d - 2) - part
        assert cr.hi > 0
        self.crudeD = IV(max(cr.hi, 0), max(cr.hi, 0))
        self.crudeN = None
        if d > 4:
            ratio = IV.q(1, d + 1)
            part = IV.q(0)
            for i in range(0, K + 1):
                part = part + (i + 1) * (i + 2) * ratio
                ratio = ratio * IV.q(d + 2 + 2 * i, 2 * (d + 2 + i))
            cr = IV.q(16 * (d - 1), (d - 2) * (d - 4)) - part
            assert cr.hi > 0
            self.crudeN = IV(max(cr.hi, 0), max(cr.hi, 0))

    # ---- lower bound for T1 + T2 + T3 at x (returns scaled integer) ------------------------------
    def lower_sum(self, x):
        d, n, K = self.d, self.n, self.K
        x = Fraction(x)
        assert 0 <= x <= 1
        m = 2 * d - (d - 1) * x
        t1 = IV.frac(Fraction(d - 1) / m)
        # T2
        y = IV.frac(n * x / m)
        A_up = IV.q(0)
        Ap_lo = IV.q(0)
        pw = IV.q(1)
        for i in range(0, K + 1):
            A_up = A_up + self.a[i] * pw
            if i + 1 <= K:
                Ap_lo = Ap_lo + (i + 1) * self.a[i + 1] * pw
            pw = pw * y
        A_up = A_up + self.restA_hi * pw
        yp = IV.frac(Fraction(2 * d * n) / (m * m))
        assert Ap_lo.lo >= 0 and A_up.hi > 0
        t2 = (2 * IV(Ap_lo.lo, Ap_lo.lo)) / IV(A_up.hi, A_up.hi) * yp
        # T3
        c = (1 - x) * self.k
        ci = IV.frac(c)
        Nacc = IV.q(0)
        Dacc = IV.q(0)
        pw = IV.q(1)
        for i in range(0, K + 1):
            if i % 2 == 0:
                Dacc = Dacc + self.tD[i] * pw
                Nacc = Nacc + self.tN[i] * pw
            else:
                Dacc = Dacc - self.tD[i] * pw
                Nacc = Nacc - self.tN[i] * pw
            pw = pw * ci
        # pw = c^(K+1), tails of the absolute series
        q = Fraction(d, 2)
        tailsD = [self.crudeD * pw]
        tailsN = [] if self.crudeN is None else [self.crudeN * pw]
        rD = c * (q + K + 1) / (K + 2)
        if rD < 1:
            tailsD.append(self.tD_next * pw / IV.frac(1 - rD))
        rN = c * (q + K + 2) / (K + 2)
        if rN < 1:
            tailsN.append(self.tN_next * pw / IV.frac(1 - rN))
        assert tailsD and tailsN, "no valid tail for L, increase K"
        tD = min(t.hi for t in tailsD)
        tN = min(t.hi for t in tailsN)
        N_low = Nacc.lo - tN
        D_up = Dacc.hi + tD
        assert N_low > 0 and D_up > 0
        t3 = IV(N_low, N_low) / IV(D_up, D_up) * IV.frac(d * self.k)
        return t1.lo + t2.lo + t3.lo, (t1.lo / ONE, t2.lo / ONE, t3.lo / ONE)

    # ---- upper bound for G at x (returns scaled integer) ------------------------------------------
    def G_upper(self, x):
        K = self.K
        x = Fraction(x)
        assert 0 <= x <= 1
        xi = IV.frac(x)
        B_lo = IV.q(0)
        Bp_hi = IV.q(0)
        pw = IV.q(1)
        pwm = IV.q(1)
        for i in range(0, K + 1):
            B_lo = B_lo + self.b[i] * pw
            if i >= 1:
                Bp_hi = Bp_hi + i * self.b[i] * pwm
            pwm = pw
            pw = pw * xi
        tail = self.tailB * pwm                     # x^K * sum_{i>K} i b_i
        Bp_up = Bp_hi.hi + tail.hi
        assert B_lo.lo > 0
        g = (2 * IV(Bp_up, Bp_up)) / IV(B_lo.lo, B_lo.lo)
        return g.hi, (Bp_up / ONE, B_lo.lo / ONE, tail.hi / ONE)

    # ---- grid search -------------------------------------------------------------------------------
    def grid(self, xmax=Fraction(1), bits=12, keep=Fraction(1, 2), verbose=True):
        """Greedy grid on dyadic rationals with denominator 2^bits (plus xmax).  Each step keeps at least the
        fraction `keep` of the gap available at its left end, so that no certified inequality is tight."""
        den = 1 << bits
        steps = []
        x0 = Fraction(0)
        while x0 < xmax:
            S, parts = self.lower_sum(x0)
            g0, _ = self.G_upper(x0)
            avail = S - g0
            if avail <= 0:
                raise RuntimeError("d=%d: no gap at x0=%s (S=%.6f, G=%.6f), increase K" % (self.d, x0, S / ONE, g0 / ONE))
            need = (avail * keep.numerator) // keep.denominator     # required gap

            def ok(x1):
                g, _ = self.G_upper(x1)
                return g + need <= S, g
            good, g = ok(xmax)
            if good:
                x1 = xmax
            else:
                lo_idx = int(x0 * den)
                hi_idx = int(xmax * den)
                if Fraction(hi_idx, den) >= xmax:
                    hi_idx -= 1
                best = None
                a_, b_ = lo_idx + 1, hi_idx
                while a_ <= b_:
                    mid = (a_ + b_) // 2
                    gd, gg = ok(Fraction(mid, den))
                    if gd:
                        best = (mid, gg)
                        a_ = mid + 1
                    else:
                        b_ = mid - 1
                if best is None:
                    raise RuntimeError("d=%d: no admissible step from x0=%s (S=%.6f), refine the grid or increase K" %
                                       (self.d, x0, S / ONE))
                x1 = Fraction(best[0], den)
                g = best[1]
            assert g < S
            steps.append({"x0": str(x0), "x1": str(x1), "lower_T123_at_x0": S / ONE, "upper_G_at_x1": g / ONE,
                          "gap": (S - g) / ONE, "T1": parts[0], "T2": parts[1], "T3": parts[2]})
            if verbose:
                print("  d=%d  [%s, %s]  lower sum ~ %.6f  G upper ~ %.6f  gap %.6f" %
                      (self.d, x0, x1, S / ONE, g / ONE, (S - g) / ONE), flush=True)
            x0 = x1
        return steps

    def verify(self, steps, min_gap=Fraction(0)):
        """Re-check a list of steps from scratch: the steps are contiguous from 0, and on each step
        (lower bound of T1+T2+T3 at x0) - (upper bound of G at x1) > min_gap, compared as exact integers."""
        prev = Fraction(0)
        worst = None
        thr = ce(min_gap.numerator, min_gap.denominator)
        for st in steps:
            x0, x1 = Fraction(st["x0"]), Fraction(st["x1"])
            assert x0 == prev and x0 < x1 <= 1
            S, _ = self.lower_sum(x0)
            g, _ = self.G_upper(x1)
            assert S - g > thr, (self.d, st)
            gap = (S - g) / ONE
            worst = gap if worst is None else min(worst, gap)
            prev = x1
        return prev, worst


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4):
        raise SystemExit("usage: python3 cert.py d K [xmax]")
    d = int(sys.argv[1])
    K = int(sys.argv[2])
    xmax = Fraction(sys.argv[3]) if len(sys.argv) > 3 else Fraction(1)
    t0 = time.time()
    C = Cert(d, K)
    print("d=%d K=%d P=%d: moments %.1fs, setup %.1fs, tail bound for B'(1) beyond K ~ %.4g %s" %
          (d, K, P, C.t_mom, time.time() - t0, C.tailB.hi / ONE, C.tailB_cands), flush=True)
    steps = C.grid(xmax=xmax)
    end, worst = C.verify(steps)
    print("CERTIFIED d=%d: margin > 0 on [0, %s] with %d steps, smallest gap %.6f  (%.1fs)" %
          (d, end, len(steps), worst, time.time() - t0))
    with open("cert_d%d_K%d_to_%s.json" % (d, K, str(xmax).replace("/", "over")), "w") as f:
        json.dump({"d": d, "K": K, "P": P, "xmax": str(xmax), "steps": steps}, f, indent=1)
