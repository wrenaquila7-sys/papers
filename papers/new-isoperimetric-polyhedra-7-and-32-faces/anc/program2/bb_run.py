"""bb_run.py -- branch and bound for one per-triangle inequality on the chart of ivcore.py.

Cell = R-interval x (square or lower-left half-square in (y0, y1)), all endpoints exact dyadics:
   R in [Rtop * iR / 2^lR, Rtop * (iR+1) / 2^lR],  Rtop = Rtop_num / 2^RTOP_SHIFT >= RMAX (checked rigorously),
   y0 in [a/2^ly, (a+1)/2^ly], y1 in [b/2^ly, (b+1)/2^ly], shape 0 = square, 1 = half-square {y0 + y1 <= (a+b+1)/2^ly}.
Lower bound on a cell = max(natural enclosure, mean-value form):
   slack(z) >= slack(c) + min_{vertices v of the cell} sum_j D_j (v_j - c_j),   D = (Clarke) gradient enclosure on the bounding box,
   valid because the cell is convex, contains c, and sum_j D_j w_j is concave in w (min over a polytope at a vertex).
Accept if the lower bound is > 0 (flag 1), or if the cell lies inside the local box N (flag 2; N is proved separately by hessian_check.py).
Otherwise split R (2 children) or (y0, y1) (4 squares / 1 square + 2 half-squares), whichever carries the larger |D_j| x width.
"""
import sys, time, json, os, functools
import numpy as np
from flint import arb
import ivcore as C

RTOP_SHIFT = 20


def A(n, shift):
    """exact dyadic n / 2^shift as an arb"""
    return arb(n) / arb(2) ** shift


class BB:
    def __init__(self, ineq, rmax_ball, nR0=4, ny0=5, N=None, lmax=44, maxeval=None, log=None, tag=''):
        """rmax_ball: arb ball enclosing RMAX (the bound on the circumradius); N: None or dict with exact arb box bounds
        {'R': (lo, hi), 'y0': (lo, hi), 'y1': (lo, hi)} given as arbs (exact points)."""
        self.ineq = ineq
        up = float(rmax_ball.upper())
        self.Rtop_num = int(np.ceil(up * 2 ** RTOP_SHIFT)) + 1
        self.Rtop = A(self.Rtop_num, RTOP_SHIFT)
        assert self.Rtop > rmax_ball  # rigorous: Rtop >= every point of the RMAX ball
        self.nR0 = nR0
        self.ny0 = ny0
        self.N = N
        self.lmax = lmax
        self.maxeval = maxeval
        self.log = log or sys.stdout
        self.tag = tag
        self.leaves = []   # (iR, lR, a, b, ly, shape, flag, lb)
        self.fail = []
        self.neval = 0
        self.npoint = 0

    def Rend(self, i, l):
        return A(self.Rtop_num * i, RTOP_SHIFT + l)

    def inN(self, Rlo, Rhi, y0lo, y0hi, y1lo, y1hi):
        if self.N is None:
            return False
        N = self.N
        return (Rlo >= N['R'][0] and Rhi <= N['R'][1] and y0lo >= N['y0'][0] and y0hi <= N['y0'][1]
                and y1lo >= N['y1'][0] and y1hi <= N['y1'][1])

    def evaluate(self, cell):
        iR, lR, a, b, ly, sh = cell
        Rlo = self.Rend(iR, lR); Rhi = self.Rend(iR + 1, lR)
        y0lo = A(a, ly); y0hi = A(a + 1, ly); y1lo = A(b, ly); y1hi = A(b + 1, ly)
        if self.inN(Rlo, Rhi, y0lo, y0hi, y1lo, y1hi):
            return 2, None, None
        Rb = Rlo.union(Rhi); y0b = y0lo.union(y0hi); y1b = y1lo.union(y1hi)
        val, D, tz = self.ineq.box(Rb, y0b, y1b)
        self.neval += 1
        lb = val.lower()
        if lb > 0:
            return 1, lb, D
        # mean-value form with sign-pinned centre
        def pick(Dj, lo, hi):
            if Dj.lower() >= 0:
                return lo, 0
            if Dj.upper() <= 0:
                return hi, 0
            return (lo + hi) / 2, 1
        Rc, sR = pick(D[0], Rlo, Rhi)
        y0c, s0 = pick(D[1], y0lo, y0hi)
        y1c, s1 = pick(D[2], y1lo, y1hi)
        L = A(1, ly)
        if sh == 0:
            yv = [(y0lo, y1lo), (y0hi, y1lo), (y0lo, y1hi), (y0hi, y1hi)]
        else:
            yv = [(y0lo, y1lo), (y0hi, y1lo), (y0lo, y1hi)]
            lim = y0lo + y1lo + L
            ex = (y0c + y1c) - lim
            if ex > 0:
                e = ex / 2
                y0c = y0c - e; y1c = y1c - e
                if y0c < y0lo:
                    y1c = y1c - (y0lo - y0c); y0c = y0lo
                if y1c < y1lo:
                    y0c = y0c - (y1lo - y1c); y1c = y1lo
        cands = [(Rc, y0c, y1c)]
        if sR or s0 or s1:
            if sh == 0:
                cands.append(((Rlo + Rhi) / 2, (y0lo + y0hi) / 2, (y1lo + y1hi) / 2))
            else:
                cands.append(((Rlo + Rhi) / 2, y0lo + L / 3, y1lo + L / 3))
        best = lb
        for (rc, ac, bc) in cands:
            fc = self.ineq.point(rc, ac, bc)
            self.npoint += 1
            m = None
            for Rv in (Rlo, Rhi):
                for (av, bv) in yv:
                    t = D[0] * (Rv - rc) + D[1] * (av - ac) + D[2] * (bv - bc)
                    m = t if m is None else m.min(t)
            cand = (fc + m).lower()
            if cand > best:
                best = cand
            if best > 0:
                break
        if best > 0:
            return 1, best, D
        return 0, best, D

    def children(self, cell, D):
        iR, lR, a, b, ly, sh = cell
        wR = float(self.Rtop) / 2 ** lR
        wy = 1.0 / 2 ** ly
        def mag(x):
            return max(abs(float(x.lower())), abs(float(x.upper())))
        cR = mag(D[0]) * wR
        cy = (mag(D[1]) + mag(D[2])) * wy
        if cR > cy:
            return [(2 * iR, lR + 1, a, b, ly, sh), (2 * iR + 1, lR + 1, a, b, ly, sh)]
        a2, b2 = 2 * a, 2 * b
        if sh == 0:
            return [(iR, lR, a2, b2, ly + 1, 0), (iR, lR, a2 + 1, b2, ly + 1, 0), (iR, lR, a2, b2 + 1, ly + 1, 0),
                    (iR, lR, a2 + 1, b2 + 1, ly + 1, 0)]
        return [(iR, lR, a2, b2, ly + 1, 0), (iR, lR, a2 + 1, b2, ly + 1, 1), (iR, lR, a2, b2 + 1, ly + 1, 1)]

    def initial(self):
        n = 2 ** self.ny0
        cells = []
        for iR in range(2 ** self.nR0):
            for a in range(n):
                for b in range(n - a):
                    sh = 1 if a + b == n - 1 else 0
                    cells.append((iR, self.nR0, a, b, self.ny0, sh))
        return cells

    def run(self):
        t0 = time.time()
        stack = self.initial()
        stack.reverse()
        nproc = 0
        minlb = None
        lastlog = t0
        while stack:
            cell = stack.pop()
            nproc += 1
            flag, lb, D = self.evaluate(cell)
            if flag in (1, 2):
                self.leaves.append(cell + (flag, float(lb) if lb is not None else float('nan')))
                if flag == 1 and (minlb is None or float(lb) < minlb):
                    minlb = float(lb)
            elif flag == -2:   # certified violation (returned only by subclasses that test a centre point)
                self.fail.append(cell + (-2, float(lb)))
                self.leaves.append(cell + (-2, float(lb)))
            else:
                if cell[1] >= self.lmax or cell[4] >= self.lmax:
                    self.fail.append(cell + (0, float(lb)))
                    self.leaves.append(cell + (0, float(lb)))
                else:
                    stack.extend(self.children(cell, D))
            if self.maxeval and self.neval > self.maxeval:
                print('[%s] MAXEVAL reached; %d cells pending' % (self.tag, len(stack)), file=self.log, flush=True)
                for c in stack:
                    self.leaves.append(c + (-1, float('nan')))
                break
            now = time.time()
            if now - lastlog > 60:
                lastlog = now
                print('[%s] %.0fs processed %d evals %d leaves %d pending %d fails %d minlb %s' %
                      (self.tag, now - t0, nproc, self.neval, len(self.leaves), len(stack), len(self.fail), minlb),
                      file=self.log, flush=True)
        self.seconds = time.time() - t0
        self.minlb = minlb
        return self

    def volume_check(self):
        """exact check that the leaves tile the domain: sum of (R-length fraction) x (y-area) = 1 x 1/2, in exact integers."""
        from fractions import Fraction
        tot = Fraction(0)
        for (iR, lR, a, b, ly, sh, flag, lb) in self.leaves:
            area = Fraction(1, 4 ** ly) * (Fraction(1, 2) if sh else 1)
            tot += Fraction(1, 2 ** lR) * area
        return tot == Fraction(1, 2), tot

    def save(self, path):
        arr = np.array([l[:7] for l in self.leaves], dtype=np.int64)
        lbs = np.array([l[7] for l in self.leaves], dtype=np.float64)
        np.savez_compressed(path, cells=arr, lb=lbs, Rtop_num=self.Rtop_num, RTOP_SHIFT=RTOP_SHIFT)
