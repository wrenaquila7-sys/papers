"""ivcore.py -- interval core of the second verification program.

Arithmetic: arb balls (python-flint), outward rounding by construction.

Chart: z = (R, y0, y1), h_k = pi * y_k, y2 = 1 - y0 - y1, domain R in [0, RTOP], y0, y1 >= 0, y0 + y1 <= 1.
h_k = psi_k / 2 is half the arc of the circumscribed circle cut off by side k (side k is opposite corner k, and the arc does not
contain corner k).

Per-triangle quantities:
    u_k     = sin R sin h_k = sin(theta_k / 2)
    theta_k = 2 asin(u_k)
    s_k     = tan R cos h_k / sqrt(1 - u_k^2)
    t_k s_k = tan R sin R sin h_k cos h_k / (1 - u_k^2)
    tau     = (1/3) sum_k t_k s_k
    q       = sin^2(R/2)
    d_k     = atan( 2 q sin h_k cos h_k / (1 - 2 q sin^2 h_k) )        (= h_k - phi_k, phi_k = atan2(cos R sin h_k, cos h_k))
    alpha_k = h_k + d_{k+1} + d_{k+2}                                  (corner angle at corner k)
The alpha formula has no atan2 branch cut: 1 - 2 q sin^2 h >= cos R > 0 on the whole domain.
"""
from flint import arb, ctx
from fractions import Fraction
import math

ctx.prec = 64

_PI_CACHE = {}


def pi():
    """pi at the current working precision (cached per precision)"""
    p = ctx.prec
    if p not in _PI_CACHE:
        _PI_CACHE[p] = arb.pi()
    return _PI_CACHE[p]


PI = pi()   # 64-bit ball; geom() calls pi() so that higher-precision runs get a matching pi
ZERO = arb(0)
ONE = arb(1)


def iv(lo, hi):
    """smallest ball containing the two balls (or numbers) lo and hi"""
    lo = arb(lo); hi = arb(hi)
    return lo.union(hi)


def frac_to_arb(fr):
    fr = Fraction(fr)
    return arb(fr.numerator) / arb(fr.denominator)


class AD:
    """first-order forward AD over arb balls: value v and gradient g (list of arb)."""
    __slots__ = ('v', 'g')

    def __init__(self, v, g):
        self.v = v
        self.g = g

    def __add__(self, o):
        if isinstance(o, AD):
            return AD(self.v + o.v, [a + b for a, b in zip(self.g, o.g)])
        return AD(self.v + o, self.g)
    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, AD):
            return AD(self.v - o.v, [a - b for a, b in zip(self.g, o.g)])
        return AD(self.v - o, self.g)

    def __rsub__(self, o):
        return AD(o - self.v, [-a for a in self.g])

    def __neg__(self):
        return AD(-self.v, [-a for a in self.g])

    def __mul__(self, o):
        if isinstance(o, AD):
            return AD(self.v * o.v, [self.v * b + o.v * a for a, b in zip(self.g, o.g)])
        return AD(self.v * o, [a * o for a in self.g])
    __rmul__ = __mul__

    def __truediv__(self, o):
        if isinstance(o, AD):
            q = self.v / o.v
            return AD(q, [(a - q * b) / o.v for a, b in zip(self.g, o.g)])
        return AD(self.v / o, [a / o for a in self.g])

    def __rtruediv__(self, o):
        q = o / self.v
        return AD(q, [-(q * a) / self.v for a in self.g])


def _un(x, f, df):
    if isinstance(x, AD):
        d = df(x.v)
        return AD(f(x.v), [d * a for a in x.g])
    return f(x)


# AD methods for the elementary functions (other AD classes, e.g. ivhess.AD2, implement the same method names)
def _ad_sin_cos(self):
    s, c = self.v.sin_cos()
    return AD(s, [c * a for a in self.g]), AD(c, [-s * a for a in self.g])


def _ad_sqrt(self):
    r = self.v.sqrt()
    return AD(r, [a / (2 * r) for a in self.g])


AD._sin_cos = _ad_sin_cos
AD._sqrt = _ad_sqrt
AD._atan = lambda self: _un(self, lambda v: v.atan(), lambda v: 1 / (1 + v * v))
AD._asin = lambda self: _un(self, lambda v: v.asin(), lambda v: 1 / (1 - v * v).sqrt())


def sin_cos(x):
    return x._sin_cos() if hasattr(x, '_sin_cos') else x.sin_cos()


def sin(x):
    return sin_cos(x)[0] if hasattr(x, '_sin_cos') else x.sin()


def cos(x):
    return sin_cos(x)[1] if hasattr(x, '_sin_cos') else x.cos()


def sqrt(x):
    return x._sqrt() if hasattr(x, '_sqrt') else x.sqrt()


def atan(x):
    return x._atan() if hasattr(x, '_atan') else x.atan()


def asin(x):
    return x._asin() if hasattr(x, '_asin') else x.asin()


def geom(R, y0, y1):
    """per-triangle quantities in the chart (R, y0, y1).  R, y0, y1: arb or AD.  Returns dict with lists theta, s, alpha and tau."""
    y2 = 1 - y0 - y1
    ys = (y0, y1, y2)
    sR, cR = sin_cos(R)
    tR = sR / cR
    sh2 = sin(R * 0.5)
    q = sh2 * sh2
    theta = []
    s = []
    ts = []
    d = []
    hs = []
    P = pi()
    for y in ys:
        h = P * y
        hs.append(h)
        sh, ch = sin_cos(h)
        u = sR * sh
        w = 1 - u * u
        cw = sqrt(w)
        theta.append(2 * asin(u))
        s.append(tR * ch / cw)
        shch = sh * ch
        ts.append(tR * sR * shch / w)
        d.append(atan((2 * q * shch) / (1 - 2 * q * sh * sh)))
    tau = (ts[0] + ts[1] + ts[2]) / 3
    alpha = [hs[0] + d[1] + d[2], hs[1] + d[2] + d[0], hs[2] + d[0] + d[1]]
    return {'theta': theta, 's': s, 'tau': tau, 'alpha': alpha}


# ----------------------------------------------------------------------------------------------------------------------
# bilinear tables: exact rational knots and node values; enclosures of the value and of the Clarke gradient on rectangles
# ----------------------------------------------------------------------------------------------------------------------
class Table:
    """General bilinear table H(theta, s) on knots tk (increasing) x sk (increasing) with node values V[i][j] (Fractions).
    theta is clipped to [tk[0], tk[-1]], s to [sk[0], sk[-1]] (as in the definition of the tables)."""

    def __init__(self, tk, sk, V, name=''):
        self.name = name
        self.tk = [Fraction(t) for t in tk]
        self.sk = [Fraction(t) for t in sk]
        self.V = [[Fraction(v) for v in row] for row in V]
        self.NT = len(self.tk)
        self.NS = len(self.sk)
        assert len(self.V) == self.NT and all(len(r) == self.NS for r in self.V)
        assert all(self.tk[i] < self.tk[i + 1] for i in range(self.NT - 1))
        assert all(self.sk[j] < self.sk[j + 1] for j in range(self.NS - 1))
        self.tkf = [float(t) for t in self.tk]
        self.skf = [float(t) for t in self.sk]
        self.tka = [frac_to_arb(t) for t in self.tk]
        self.ska = [frac_to_arb(t) for t in self.sk]
        self.Va = [[frac_to_arb(v) for v in row] for row in self.V]
        # zero detection per cell: cell (i,j) is identically zero iff its 4 nodes are 0
        self.cellzero = [[(self.V[i][j] == 0 and self.V[i + 1][j] == 0 and self.V[i][j + 1] == 0 and self.V[i + 1][j + 1] == 0)
                          for j in range(self.NS - 1)] for i in range(self.NT - 1)]
        # exact per-cell slopes for the Clarke gradient: dH/dtheta at s = sk[j] and sk[j+1]; dH/ds at theta = tk[i], tk[i+1]
        self.dth = [[None] * (self.NS - 1) for _ in range(self.NT - 1)]
        self.dsl = [[None] * (self.NS - 1) for _ in range(self.NT - 1)]
        for i in range(self.NT - 1):
            Dt = self.tk[i + 1] - self.tk[i]
            for j in range(self.NS - 1):
                Ds = self.sk[j + 1] - self.sk[j]
                a0 = (self.V[i + 1][j] - self.V[i][j]) / Dt      # dH/dtheta on the row s = sk[j]
                a1 = (self.V[i + 1][j + 1] - self.V[i][j + 1]) / Dt  # on s = sk[j+1]
                b0 = (self.V[i][j + 1] - self.V[i][j]) / Ds      # dH/ds on theta = tk[i]
                b1 = (self.V[i + 1][j + 1] - self.V[i + 1][j]) / Ds  # on theta = tk[i+1]
                self.dth[i][j] = (frac_to_arb(a0), frac_to_arb(a1))
                self.dsl[i][j] = (frac_to_arb(b0), frac_to_arb(b1))
        self.allzero = all(all(v == 0 for v in row) for row in self.V)

    def nondecreasing_in_s(self):
        return all(self.V[i][j] <= self.V[i][j + 1] for i in range(self.NT) for j in range(self.NS - 1))

    def _cells(self, lo, hi, kf):
        """indices of cells [k_m, k_{m+1}] meeting [lo, hi] (floats, already clipped into the knot range); conservative"""
        n = len(kf) - 1
        # first cell whose right end >= lo; last cell whose left end <= hi (with a relative tolerance: superset)
        eps = 1e-12
        a = 0
        while a < n - 1 and kf[a + 1] < lo - eps:
            a += 1
        b = n - 1
        while b > 0 and kf[b] > hi + eps:
            b -= 1
        if b < a:
            b = a
        return a, b

    def enclose(self, TH, S, need_grad=True):
        """TH, S: arb balls enclosing theta and s.  Returns (value ball, dH/dtheta ball, dH/ds ball) enclosing the range of H
        and of its Clarke generalized gradient over the rectangle TH x S (with clipping)."""
        tl = TH.lower(); th = TH.upper(); sl = S.lower(); sh = S.upper()
        tlf = float(tl); thf = float(th); slf = float(sl); shf = float(sh)
        T0, T1 = self.tkf[0], self.tkf[-1]
        S0, S1 = self.skf[0], self.skf[-1]
        clip_t = (tlf < T0) or (thf > T1)
        clip_s = (slf < S0) or (shf > S1)
        # clipped rectangle as arb endpoints
        if thf <= T0:
            ta, tb = self.tka[0], self.tka[0]
        elif tlf >= T1:
            ta, tb = self.tka[-1], self.tka[-1]
        else:
            ta = tl if tlf > T0 else self.tka[0]
            tb = th if thf < T1 else self.tka[-1]
        if shf <= S0:
            sa, sb = self.ska[0], self.ska[0]
        elif slf >= S1:
            sa, sb = self.ska[-1], self.ska[-1]
        else:
            sa = sl if slf > S0 else self.ska[0]
            sb = sh if shf < S1 else self.ska[-1]
        i0, i1 = self._cells(float(ta), float(tb), self.tkf)
        j0, j1 = self._cells(float(sa), float(sb), self.skf)
        val = None
        gt = None
        gs = None
        for i in range(i0, i1 + 1):
            ti0 = self.tka[i]; ti1 = self.tka[i + 1]
            # sub-interval in theta: [max(ta, ti0), min(tb, ti1)] -- as balls; use max/min of balls (conservative)
            ua = ta.max(ti0); ub = tb.min(ti1)
            Dt = ti1 - ti0
            for j in range(j0, j1 + 1):
                sj0 = self.ska[j]; sj1 = self.ska[j + 1]
                va = sa.max(sj0); vb = sb.min(sj1)
                if self.cellzero[i][j]:
                    cv = ZERO
                    cgt = ZERO
                    cgs = ZERO
                else:
                    Ds = sj1 - sj0
                    V00 = self.Va[i][j]; V10 = self.Va[i + 1][j]; V01 = self.Va[i][j + 1]; V11 = self.Va[i + 1][j + 1]
                    # local coordinates in [0,1] (balls), corners
                    us = ((ua - ti0) / Dt, (ub - ti0) / Dt)
                    vs = ((va - sj0) / Ds, (vb - sj0) / Ds)
                    cv = None
                    for uu in us:
                        for vv in vs:
                            f = V00 * (1 - uu) * (1 - vv) + V10 * uu * (1 - vv) + V01 * (1 - uu) * vv + V11 * uu * vv
                            cv = f if cv is None else cv.union(f)
                    if need_grad:
                        a0, a1 = self.dth[i][j]
                        b0, b1 = self.dsl[i][j]
                        cgt = (a0 * (1 - vs[0]) + a1 * vs[0]).union(a0 * (1 - vs[1]) + a1 * vs[1])
                        cgs = (b0 * (1 - us[0]) + b1 * us[0]).union(b0 * (1 - us[1]) + b1 * us[1])
                    else:
                        cgt = cgs = ZERO
                val = cv if val is None else val.union(cv)
                if need_grad:
                    gt = cgt if gt is None else gt.union(cgt)
                    gs = cgs if gs is None else gs.union(cgs)
        if need_grad:
            if clip_t:
                gt = gt.union(ZERO)
            if clip_s:
                gs = gs.union(ZERO)
        return val, gt, gs

    def point_float(self, t, s):
        """float evaluation (for tests only; not used in any proof)"""
        t = min(max(t, self.tkf[0]), self.tkf[-1])
        s = min(max(s, self.skf[0]), self.skf[-1])
        i = 0
        while i < self.NT - 2 and self.tkf[i + 1] < t:
            i += 1
        j = 0
        while j < self.NS - 2 and self.skf[j + 1] < s:
            j += 1
        u = (t - self.tkf[i]) / (self.tkf[i + 1] - self.tkf[i])
        v = (s - self.skf[j]) / (self.skf[j + 1] - self.skf[j])
        V = self.V
        return float(V[i][j]) * (1 - u) * (1 - v) + float(V[i + 1][j]) * u * (1 - v) + float(V[i][j + 1]) * (1 - u) * v + float(V[i + 1][j + 1]) * u * v


def odd_table(tk, sk_pos, Vpos, name=''):
    """odd extension: sk_pos[0] must be 0 and Vpos[i][0] must be 0; returns the general table on [-s_max, s_max]."""
    assert Fraction(sk_pos[0]) == 0
    assert all(Fraction(r[0]) == 0 for r in Vpos)
    sk = [-Fraction(x) for x in reversed(sk_pos[1:])] + [Fraction(x) for x in sk_pos]
    V = [[-Fraction(x) for x in reversed(r[1:])] + [Fraction(x) for x in r] for r in Vpos]
    return Table(tk, sk, V, name)


class Term:
    """F(theta, s) = sigma * H(theta, sigma * s)"""

    def __init__(self, table, sigma):
        assert sigma in (1, -1)
        self.T = table
        self.sigma = sigma

    def enclose(self, TH, S, need_grad=True):
        if self.sigma == 1:
            return self.T.enclose(TH, S, need_grad)
        v, gt, gs = self.T.enclose(TH, -S, need_grad)
        # F = -H(theta, -s): dF/dtheta = -H_theta, dF/ds = +H_s
        if need_grad:
            return -v, -gt, gs
        return -v, None, None


class Inequality:
    """slack(z) = tau - sum_k lam_k alpha_k - sum_k F_k(theta_k, s_k) - c   with lam_k, c arb balls, F_k Terms (or None)."""

    def __init__(self, lam, c, terms, name=''):
        self.lam = list(lam)
        self.c = c
        self.terms = list(terms)
        self.name = name

    def point(self, R, y0, y1):
        """enclosure of the slack at one point (R, y0, y1 given as arb balls, typically exact)"""
        g = geom(R, y0, y1)
        val = g['tau'] - self.c
        for k in range(3):
            val = val - self.lam[k] * g['alpha'][k]
            if self.terms[k] is not None:
                v, _, _ = self.terms[k].enclose(g['theta'][k], g['s'][k], need_grad=False)
                val = val - v
        return val

    def box(self, R, y0, y1):
        """R, y0, y1: arb balls (intervals) describing a box.  Returns (natural enclosure of the slack over the box,
        enclosure of the (Clarke) gradient [d/dR, d/dy0, d/dy1] over the box, flag 'tables vanish identically on the box')."""
        Rv = AD(R, [ONE, ZERO, ZERO])
        Y0 = AD(y0, [ZERO, ONE, ZERO])
        Y1 = AD(y1, [ZERO, ZERO, ONE])
        g = geom(Rv, Y0, Y1)
        val = g['tau'].v - self.c
        grad = list(g['tau'].g)
        tables_zero = True
        for k in range(3):
            a = g['alpha'][k]
            val = val - self.lam[k] * a.v
            grad = [gg - self.lam[k] * ga for gg, ga in zip(grad, a.g)]
            if self.terms[k] is not None:
                th = g['theta'][k]; s = g['s'][k]
                v, gt, gs = self.terms[k].enclose(th.v, s.v, need_grad=True)
                if not (v.is_zero() and gt.is_zero() and gs.is_zero()):
                    tables_zero = False
                val = val - v
                grad = [gg - gt * a1 - gs * a2 for gg, a1, a2 in zip(grad, th.g, s.g)]
        return val, grad, tables_zero
