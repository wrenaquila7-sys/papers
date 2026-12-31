import sys, json, zipfile, struct, ast, time, random
from fractions import Fraction
from math import isqrt
P = 110
ONE = 1 << P

def read_npz(path):
    out = {}
    with zipfile.ZipFile(path) as z:
        for name in z.namelist():
            raw = z.read(name)
            assert raw[:6] == b'\x93NUMPY'
            major = raw[6]
            if major == 1:
                hl = struct.unpack('<H', raw[8:10])[0]
                off = 10
            else:
                hl = struct.unpack('<I', raw[8:12])[0]
                off = 12
            hdr = ast.literal_eval(raw[off:off + hl].decode('latin1'))
            data = raw[off + hl:]
            shape = hdr['shape']
            descr = hdr['descr']
            n = 1
            for s in shape:
                n *= s
            assert not hdr['fortran_order']
            if descr == '<f8':
                vals = list(struct.unpack('<%dd' % n, data[:8 * n]))
            elif descr == '|u1':
                vals = list(data[:n])
            elif descr.startswith('<U') or descr.startswith('|S'):
                w = int(descr[2:])
                vals = [data[i * 4 * w:(i + 1) * 4 * w].decode('utf-32-le').rstrip('\x00') for i in range(n)] if descr.startswith('<U') else None
            else:
                vals = None
            key = name[:-4] if name.endswith('.npy') else name
            if vals is not None and len(shape) == 2:
                vals = [vals[i * shape[1]:(i + 1) * shape[1]] for i in range(shape[0])]
            elif vals is not None and len(shape) == 0:
                vals = vals[0]
            out[key] = vals
    return out

def fdiv(a, b):
    return a // b

def cdiv(a, b):
    return -(-a // b)

class I:
    __slots__ = ('l', 'h')

    def __init__(self, l, h):
        assert l <= h, (l, h)
        self.l, self.h = (l, h)

    @staticmethod
    def frac(q):
        q = Fraction(q)
        return I(fdiv(q.numerator * ONE, q.denominator), cdiv(q.numerator * ONE, q.denominator))

    @staticmethod
    def flt(x):
        return I.frac(Fraction(x))

    def __add__(a, b):
        if type(b).__name__ == 'D':
            return NotImplemented
        if not isinstance(b, I):
            b = I.frac(b)
        return I(a.l + b.l, a.h + b.h)
    __radd__ = __add__

    def __neg__(a):
        return I(-a.h, -a.l)

    def __sub__(a, b):
        if type(b).__name__ == 'D':
            return NotImplemented
        if not isinstance(b, I):
            b = I.frac(b)
        return I(a.l - b.h, a.h - b.l)

    def __rsub__(a, b):
        return I.frac(b) - a

    def __mul__(a, b):
        if type(b).__name__ == 'D':
            return NotImplemented
        if not isinstance(b, I):
            b = Fraction(b)
            if b.denominator == 1:
                k = b.numerator
                return I(a.l * k, a.h * k) if k >= 0 else I(a.h * k, a.l * k)
            b = I.frac(b)
        p = (a.l * b.l, a.l * b.h, a.h * b.l, a.h * b.h)
        return I(fdiv(min(p), ONE), cdiv(max(p), ONE))
    __rmul__ = __mul__

    def inv(a):
        if a.l <= 0 <= a.h:
            return None
        return I(fdiv(ONE * ONE, a.h), cdiv(ONE * ONE, a.l))

    def __truediv__(a, b):
        if not isinstance(b, I):
            b = Fraction(b)
            if b.denominator == 1 and b.numerator > 0:
                return I(fdiv(a.l, b.numerator), cdiv(a.h, b.numerator))
            b = I.frac(b)
        r = b.inv()
        if r is None:
            raise ZeroDivisionError
        return a * r

    def sq(a):
        if a.l >= 0:
            return I(fdiv(a.l * a.l, ONE), cdiv(a.h * a.h, ONE))
        if a.h <= 0:
            return I(fdiv(a.h * a.h, ONE), cdiv(a.l * a.l, ONE))
        return I(0, cdiv(max(a.l * a.l, a.h * a.h), ONE))

    def sqrt(a):
        assert a.h >= 0
        lo = isqrt(max(a.l, 0) * ONE)
        r = isqrt(a.h * ONE)
        hi = r if r * r == a.h * ONE else r + 1
        return I(lo, hi)

    def hull(a, b):
        return I(min(a.l, b.l), max(a.h, b.h))

    def lo_f(self):
        return Fraction(self.l, ONE)

def _atan_inv_series(n):
    s_l = s_h = 0
    k = 0
    while True:
        t = Fraction(1, (2 * k + 1) * n ** (2 * k + 1))
        if t < Fraction(1, 1 << P + 8):
            break
        if k % 2 == 0:
            s_l += t
            s_h += t
        else:
            s_l -= t
            s_h -= t
        k += 1
    rem = Fraction(1, (2 * k + 1) * n ** (2 * k + 1))
    return (Fraction(s_l) - rem, Fraction(s_h) + rem)
_a5 = _atan_inv_series(5)
_a239 = _atan_inv_series(239)
PI = I(fdiv((16 * _a5[0] - 4 * _a239[1]).numerator * ONE, (16 * _a5[0] - 4 * _a239[1]).denominator), cdiv((16 * _a5[1] - 4 * _a239[0]).numerator * ONE, (16 * _a5[1] - 4 * _a239[0]).denominator))
assert PI.l < 355 * ONE // 113 + 1 and PI.h > 314159 * ONE // 100000
HALFPI = PI / 2

def _series_sin(x):
    K = 22
    x2 = x.sq()
    term = x
    acc = x
    for k in range(1, K + 1):
        term = term * x2 / (2 * k * (2 * k + 1))
        acc = acc - term if k % 2 == 1 else acc + term
    m = max(abs(x.l), abs(x.h)) + 1
    r = cdiv(m ** (2 * K + 3), ONE ** (2 * K + 2))
    f = 1
    for j in range(2, 2 * K + 4):
        f *= j
    r = cdiv(r, f) + 1
    return I(acc.l - r, acc.h + r)

def _series_cos(x):
    K = 22
    x2 = x.sq()
    term = I(ONE, ONE)
    acc = I(ONE, ONE)
    for k in range(1, K + 1):
        term = term * x2 / ((2 * k - 1) * (2 * k))
        acc = acc - term if k % 2 == 1 else acc + term
    m = max(abs(x.l), abs(x.h)) + 1
    r = cdiv(m ** (2 * K + 2), ONE ** (2 * K + 1))
    f = 1
    for j in range(2, 2 * K + 3):
        f *= j
    r = cdiv(r, f) + 1
    return I(acc.l - r, acc.h + r)
SAFE = I.frac(Fraction(15707963267, 10 ** 10))

def sin_pt(x):
    if x.h <= SAFE.l:
        return _series_sin(x)
    return _series_sin(PI - x)

def cos_pt(x):
    if x.h <= SAFE.l and x.l >= -SAFE.l:
        return _series_cos(x)
    return -_series_cos(PI - x)

def isin(X):
    a, b = (sin_pt(I(X.l, X.l)), sin_pt(I(X.h, X.h)))
    if X.h < HALFPI.l:
        return I(a.l, b.h)
    if X.l > HALFPI.h:
        return I(b.l, a.h)
    return I(min(a.l, b.l), ONE)

def icos(X):
    a, b = (cos_pt(I(X.l, X.l)), cos_pt(I(X.h, X.h)))
    if X.l >= 0:
        return I(b.l, a.h)
    if X.h <= 0:
        return I(a.l, b.h)
    return I(min(a.l, b.l), ONE)

def _atan01(z):
    for _ in range(3):
        z = z / (1 + (1 + z.sq()).sqrt())
    assert z.h * 10 < ONE
    K = 30
    z2 = z.sq()
    term = z
    acc = z
    for k in range(1, K + 1):
        term = term * z2
        t = term / (2 * k + 1)
        acc = acc - t if k % 2 == 1 else acc + t
    r = cdiv(z.h ** (2 * K + 3), ONE ** (2 * K + 2) * (2 * K + 3)) + 1
    return I(acc.l - r, acc.h + r) * 8

def atan_pt(y):
    if y.l >= 0:
        if y.h <= ONE:
            return _atan01(y)
        return HALFPI - _atan01(I(fdiv(ONE * ONE, y.h), cdiv(ONE * ONE, y.l)))
    if y.h <= 0:
        return -atan_pt(-y)
    return atan_pt(I(y.l, 0)).hull(atan_pt(I(0, y.h)))

def iatan(Y):
    a = atan_pt(I(Y.l, Y.l))
    b = atan_pt(I(Y.h, Y.h))
    return I(a.l, b.h)

class D:
    __slots__ = ('v', 'g')

    def __init__(self, v, g):
        self.v, self.g = (v, g)

    @staticmethod
    def const(x, n=3):
        x = x if isinstance(x, I) else I.frac(x)
        return D(x, [I(0, 0)] * n)

    def __add__(a, b):
        if not isinstance(b, D):
            b = D.const(b)
        return D(a.v + b.v, [x + y for x, y in zip(a.g, b.g)])
    __radd__ = __add__

    def __neg__(a):
        return D(-a.v, [-x for x in a.g])

    def __sub__(a, b):
        if not isinstance(b, D):
            b = D.const(b)
        return a + -b

    def __rsub__(a, b):
        return D.const(b) - a

    def __mul__(a, b):
        if not isinstance(b, D):
            b = b if isinstance(b, I) else I.frac(b)
            return D(a.v * b, [x * b for x in a.g])
        return D(a.v * b.v, [x * b.v + y * a.v for x, y in zip(a.g, b.g)])
    __rmul__ = __mul__

    def __truediv__(a, b):
        if not isinstance(b, D):
            b = b if isinstance(b, I) else I.frac(b)
            r = b.inv()
            return D(a.v * r, [x * r for x in a.g])
        r = b.v.inv()
        if r is None:
            raise ZeroDivisionError
        q = a.v * r
        return D(q, [(x - q * y) * r for x, y in zip(a.g, b.g)])

    def chain(a, f, d):
        return D(f, [d * x for x in a.g])

def dsin(a):
    return a.chain(isin(a.v), icos(a.v))

def dcos(a):
    return a.chain(icos(a.v), -isin(a.v))

def dsq(a):
    return a.chain(a.v.sq(), a.v * 2)

def dsqrt(a):
    s = a.v.sqrt()
    return a.chain(s, (s * 2).inv())

def datan(a):
    return a.chain(iatan(a.v), (1 + a.v.sq()).inv())

class NUTab:

    def __init__(self, TH, SK, numer, denom):
        assert all((r[0] == 0 for r in numer)), 'table: N[i][0] != 0'
        assert all((r[j] <= r[j + 1] for r in numer for j in range(len(r) - 1))), 'table not monotone'
        full = [[-v for v in reversed(r[1:])] + list(r) for r in numer]
        SF = [-v for v in reversed(SK[1:])] + list(SK)
        assert all((TH[i] < TH[i + 1] for i in range(len(TH) - 1))) and all((SF[j] < SF[j + 1] for j in range(len(SF) - 1)))
        assert ONE % denom == 0
        self.g = [[v * (ONE // denom) for v in r] for r in full]

        def sc(q):
            v = q * ONE
            assert v.denominator == 1, 'knot not exactly representable at 2^-P'
            return int(v)
        self.th = [sc(q) for q in TH]
        self.sf = [sc(q) for q in SF]
        self.NT, self.M = (len(full), len(full[0]))
        self.st = [[Fraction(self.g[i + 1][j] - self.g[i][j], 1) / Fraction(self.th[i + 1] - self.th[i], ONE) for j in range(self.M)] for i in range(self.NT - 1)]
        self.ss = [[Fraction(self.g[i][j + 1] - self.g[i][j], 1) / Fraction(self.sf[j + 1] - self.sf[j], ONE) for j in range(self.M - 1)] for i in range(self.NT)]
        import bisect
        self._b = bisect

    def _cells(self, th, s):
        lo_t, hi_t = (self.th[0], self.th[-1])
        lo_s, hi_s = (self.sf[0], self.sf[-1])
        clip = th.l < lo_t or th.h > hi_t or s.l < lo_s or (s.h > hi_s)
        tl = min(max(th.l, lo_t), hi_t)
        th_ = min(max(th.h, lo_t), hi_t)
        sl = min(max(s.l, lo_s), hi_s)
        sh = min(max(s.h, lo_s), hi_s)
        b = self._b
        i0 = min(b.bisect_right(self.th, tl) - 1, self.NT - 2)
        i1 = min(b.bisect_right(self.th, th_) - 1, self.NT - 2)
        j0 = min(b.bisect_right(self.sf, sl) - 1, self.M - 2)
        j1 = min(b.bisect_right(self.sf, sh) - 1, self.M - 2)
        return (I(tl, th_), I(sl, sh), max(i0, 0), max(i1, 0), max(j0, 0), max(j1, 0), clip)

    def value(self, th, s):
        u, w, i0, i1, j0, j1, clip = self._cells(th, s)
        vals = [self.g[i][j] for i in range(i0, i1 + 2) for j in range(j0, j1 + 2)]
        out = I(min(vals), max(vals))
        if i0 == i1 and j0 == j1:
            g = self.g
            dth = self.th[i0 + 1] - self.th[i0]
            dsf = self.sf[j0 + 1] - self.sf[j0]
            ft = (u - I(self.th[i0], self.th[i0])) / I(dth, dth)
            fs = (w - I(self.sf[j0], self.sf[j0])) / I(dsf, dsf)
            ft = I(max(ft.l, 0), min(ft.h, ONE))
            fs = I(max(fs.l, 0), min(fs.h, ONE))
            g00, g10, g01, g11 = (g[i0][j0], g[i0 + 1][j0], g[i0][j0 + 1], g[i0 + 1][j0 + 1])
            b = I(g00, g00) + ft * I(g10 - g00, g10 - g00) + fs * I(g01 - g00, g01 - g00) + ft * fs * I(g11 - g10 - g01 + g00, g11 - g10 - g01 + g00)
            out = I(max(out.l, b.l), min(out.h, b.h))
        return out

    def slopes(self, th, s):
        u, w, i0, i1, j0, j1, clip = self._cells(th, s)
        st = [self.st[i][j] for i in range(i0, i1 + 1) for j in range(j0, j1 + 2)]
        ss = [self.ss[i][j] for i in range(i0, i1 + 2) for j in range(j0, j1 + 1)]
        if clip:
            st.append(Fraction(0))
            ss.append(Fraction(0))
        a, b2 = (min(st), max(st))
        c, d = (min(ss), max(ss))
        return (I(fdiv(a.numerator, a.denominator), cdiv(b2.numerator, b2.denominator)), I(fdiv(c.numerator, c.denominator), cdiv(d.numerator, d.denominator)))

    def F(self, th, s, sign):
        assert sign == 1
        if isinstance(th, D):
            v = self.value(th.v, s.v)
            Ht, Hs = self.slopes(th.v, s.v)
            return D(v, [Ht * a + Hs * b for a, b in zip(th.g, s.g)])
        return self.value(th, s)

def phi(h, cR):
    hv = h.v if isinstance(h, D) else h
    v = dsin(h) if isinstance(h, D) else isin(h)
    u = dcos(h) if isinstance(h, D) else icos(h)
    at = datan if isinstance(h, D) else iatan
    q12 = Fraction(12, 10)
    q195 = Fraction(195, 100)
    q035 = Fraction(35, 100)
    q28 = Fraction(28, 10)
    if Fraction(hv.h, ONE) < q12:
        return (at(cR * v / u), v, u)
    if Fraction(hv.l, ONE) > q195:
        return (at(cR * v / u) + PI, v, u)
    if Fraction(hv.l, ONE) > q035 and Fraction(hv.h, ONE) < q28:
        return (HALFPI - at(u / (cR * v)), v, u)
    return (None, v, u)

def slack(spec, R, X, Y):
    isD = isinstance(R, D)
    S = dsin if isD else isin
    C = dcos if isD else icos
    SQ = dsq if isD else lambda a: a.sq()
    SQRT = dsqrt if isD else lambda a: a.sqrt()
    AT = datan if isD else iatan
    hA = X * PI
    oneX = 1 - X
    hB = oneX * Y * PI
    hC = oneX * (1 - Y) * PI
    sR, cR = (S(R), C(R))
    tau_sum = None
    th = []
    ss = []
    ph = []
    for h in (hA, hB, hC):
        p, v, u = phi(h, cR)
        if p is None:
            return None
        sig = sR * v
        ce2 = 1 - SQ(sig)
        ce = SQRT(ce2)
        t = sig / ce
        th.append(AT(t) * 2)
        ss.append(sR / cR * (u / ce))
        term = u * v / ce2
        tau_sum = term if tau_sum is None else tau_sum + term
        ph.append(p)
    tau = SQ(sR) / cR * tau_sum / 3
    L = tau - spec['c']
    for k in range(3):
        alpha = PI - ph[(k + 1) % 3] - ph[(k + 2) % 3]
        L = L - alpha * spec['lam'][k]
        L = L - spec['tab'][k].F(th[k], ss[k], spec['sign'][k])
    return L

def lower_bound(spec, lo, hi, RMAXI):
    lo = list(lo)
    hi = list(hi)
    hiR = min(Fraction(hi[0]), Fraction(RMAXI.h, ONE))
    hi[0] = hiR
    Bx = [I(fdiv(lo[k].numerator * ONE, lo[k].denominator), cdiv(Fraction(hi[k]).numerator * ONE, Fraction(hi[k]).denominator)) for k in range(3)]
    Z = [D(Bx[k], [I(ONE, ONE) if j == k else I(0, 0) for j in range(3)]) for k in range(3)]
    try:
        L = slack(spec, *Z)
    except (ZeroDivisionError, AssertionError):
        return None
    if L is None:
        return None
    rl, rh = (list(lo), list(hi))
    for k in range(3):
        if L.g[k].l >= 0:
            rh[k] = lo[k]
        elif L.g[k].h <= 0:
            rl[k] = hi[k]
    c = [(Fraction(rl[k]) + Fraction(rh[k])) / 2 for k in range(3)]
    try:
        Lc = slack(spec, *[I.frac(c[k]) for k in range(3)])
    except (ZeroDivisionError, AssertionError):
        return None
    if Lc is None:
        return None
    tot = Lc
    for k in range(3):
        d = I(fdiv((Fraction(rl[k]) - c[k]).numerator * ONE, (Fraction(rl[k]) - c[k]).denominator), cdiv((Fraction(rh[k]) - c[k]).numerator * ONE, (Fraction(rh[k]) - c[k]).denominator))
        tot = tot + L.g[k] * d
    return Fraction(max(tot.l, L.v.l), ONE)

def constants():
    A = PI * 2 / 5
    B = PI / 3
    Z = [D(X, [I(ONE, ONE) if j == k else I(0, 0) for j in range(3)]) for k, X in enumerate((A, B, B))]

    def cside(X, Y, W):
        return (dcos(X) + dcos(Y) * dcos(W)) / (dsin(Y) * dsin(W))

    def th(cx):
        return dsqrt((1 - cx) / (1 + cx))

    def K(t, u, al):
        return (t * u * 2 - (dsq(t) + dsq(u)) * dcos(al)) / (dsin(al) * 2)
    ta, tb, tc = (th(cside(Z[0], Z[1], Z[2])), th(cside(Z[1], Z[2], Z[0])), th(cside(Z[2], Z[0], Z[1])))
    tau = (K(tb, tc, Z[0]) + K(tc, ta, Z[1]) + K(ta, tb, Z[2])) / 3
    return (tau.v, tau.g[0], tau.g[1])
CORNERS = {0: 'HHH', 1: 'LHH', 2: 'HLL', 3: 'LLL'}

def load(kind, arg, here):
    import os
    assert kind == 'f32' and arg.startswith('k')
    k = int(arg[1:])
    d = json.load(open(os.path.join(here, '..', 'cert32_C.json')))
    TH = [Fraction(float(v)) for v in d['theta_knots']]
    SK = [Fraction(float(v)) for v in d['s_knots']]
    tabs = {cl: NUTab(TH, SK, d['nodes'][cl], d['node_scale']) for cl in ('LL', 'HL', 'HH')}
    ms, l5, l6 = constants()
    kd = Fraction(d['kappa'])
    kf = Fraction(float(d['kappa']))
    KAP = I(fdiv(min(kd, kf).numerator * ONE, min(kd, kf).denominator) - 1, cdiv(max(kd, kf).numerator * ONE, max(kd, kf).denominator) + 1)
    lam = {'L': l5, 'H': l6}
    ref = {'L': PI * 2 / 5, 'H': PI / 3}
    cs = CORNERS[k]
    c = ms + KAP * Fraction(k - 1, 5)
    for i in range(3):
        c = c - lam[cs[i]] * ref[cs[i]]
    side = [''.join(sorted(cs[(i + 1) % 3] + cs[(i + 2) % 3])) for i in range(3)]
    return dict(lam=[lam[cs[i]] for i in range(3)], c=c, tab=[tabs[side[i]] for i in range(3)], sign=[1, 1, 1], consts=(ms, l5, l6))

def coverage(los, his):
    SH = 48

    def toint(v, cell):
        q = Fraction(v) * (1 << SH)
        assert q.denominator == 1, 'box corner not dyadic enough'
        return int(q)
    cellw = [(1 << SH) // 64, (1 << SH) // 32, (1 << SH) // 32]
    boxes = set()
    for lo, hi in zip(los, his):
        key = tuple((toint(lo[k], cellw[k]) for k in range(3))) + tuple((toint(hi[k], cellw[k]) for k in range(3)))
        assert key not in boxes, 'duplicate box'
        assert all((key[k] < key[3 + k] for k in range(3)))
        boxes.add(key)
    changed = True
    while changed:
        changed = False
        order = sorted(boxes, key=lambda b: (b[3] - b[0]) * (b[4] - b[1]) * (b[5] - b[2]))
        for b in order:
            if b not in boxes:
                continue
            if all((b[3 + k] - b[k] == cellw[k] for k in range(3))):
                continue
            for d in range(3):
                w = b[3 + d] - b[d]
                if 2 * w > cellw[d]:
                    continue
                lo_par = b[d] if b[d] // w % 2 == 0 else b[d] - w
                if b[d] % w != 0:
                    continue
                sib = list(b)
                if lo_par == b[d]:
                    sib[d] += w
                    sib[3 + d] += w
                else:
                    sib[d] -= w
                    sib[3 + d] -= w
                sib = tuple(sib)
                if sib in boxes:
                    par = list(b)
                    par[d] = lo_par
                    par[3 + d] = lo_par + 2 * w
                    par = tuple(par)
                    assert par not in boxes, 'overlap detected'
                    boxes.discard(b)
                    boxes.discard(sib)
                    boxes.add(par)
                    changed = True
                    break
    target = set()
    for i in range(51):
        for j in range(32):
            for k in range(16):
                target.add((i * cellw[0], j * cellw[1], k * cellw[2], (i + 1) * cellw[0], (j + 1) * cellw[1], (k + 1) * cellw[2]))
    return (boxes == target, len(boxes))

def coverage2(los, his):
    SH = 48

    def toint(v):
        q = Fraction(v) * (1 << SH)
        assert q.denominator == 1, 'box corner not dyadic enough'
        return int(q)
    cellw = [(1 << SH) // 64, (1 << SH) // 32, (1 << SH) // 32]
    ncell = [51, 32, 16]
    cells = {}
    for lo, hi in zip(los, his):
        b = tuple((toint(lo[k]) for k in range(3))) + tuple((toint(hi[k]) for k in range(3)))
        assert all((b[k] < b[3 + k] for k in range(3))), 'empty box'
        key = tuple((b[k] // cellw[k] for k in range(3)))
        cells.setdefault(key, []).append(b)
    if set(cells) != {(i, j, k) for i in range(ncell[0]) for j in range(ncell[1]) for k in range(ncell[2])}:
        return (False, 'cell set mismatch')
    for key, boxes in cells.items():
        root = tuple((key[k] * cellw[k] for k in range(3))) + tuple(((key[k] + 1) * cellw[k] for k in range(3)))
        stack = [(root, boxes)]
        while stack:
            reg, bx = stack.pop()
            if not bx:
                return (False, 'gap in region %s' % (reg,))
            if len(bx) == 1:
                if bx[0] != reg:
                    return (False, 'box %s does not fill region %s' % (bx[0], reg))
                continue
            done = False
            for d in range(3):
                w = reg[3 + d] - reg[d]
                if w < 2 or w % 2:
                    continue
                mid = reg[d] + w // 2
                lower = [b for b in bx if b[3 + d] <= mid]
                if len(lower) == len(bx):
                    continue
                upper = [b for b in bx if b[d] >= mid]
                if len(lower) + len(upper) != len(bx):
                    continue
                r1 = list(reg)
                r1[3 + d] = mid
                r2 = list(reg)
                r2[d] = mid
                stack.append((tuple(r1), lower))
                stack.append((tuple(r2), upper))
                done = True
                break
            if not done:
                return (False, 'region %s with %d boxes cannot be split' % (reg, len(bx)))
    return (True, 'ok')
if __name__ == '__main__':
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    path = sys.argv[1]
    sample = int(sys.argv[sys.argv.index('--sample') + 1]) if '--sample' in sys.argv else 0
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    cov_only = '--coverage-only' in sys.argv
    z = read_npz(path)
    kind, arg = (z['kind'], z['arg'])
    spec = load(kind, arg, here)
    RMAXI = PI * 451 / 1800
    ms, l5, l6 = spec['consts']
    print('constants from definitions: m* in [%.17g, %.17g], lam5 in [%.17g, %.17g], lam6 in [%.17g, %.17g]' % tuple((float(Fraction(v, ONE)) for x in (ms, l5, l6) for v in (x.l, x.h))), flush=True)
    lo, hi, fl = (z['lo'], z['hi'], z['flag'])
    n = len(lo)
    t0 = time.time()
    for i in range(n):
        if fl[i] == 0:
            assert Fraction(lo[i][0]) > Fraction(RMAXI.h, ONE), 'dropped box not outside R > RMAX'
    if any((f == 2 for f in fl)):
        nb = json.load(open(os.path.join(here, 'N_box32.json')))
        for i in range(n):
            if fl[i] == 2:
                assert all((Fraction(lo[i][k]) >= Fraction(nb['lo'][k]) and Fraction(hi[i][k]) <= Fraction(nb['hi'][k]) for k in range(3)))
    ok_cov, nleft = coverage2(lo, hi) if '--no-coverage' not in sys.argv else (None, -1)
    print('replay %s (%s %s): %d boxes; flags 0/1/2 = %d/%d/%d; exact tiling of the 51x32x16 grid (recursive midpoint partition): %s (%s) | %.1f s' % (path, kind, arg, n, fl.count(0), fl.count(1), fl.count(2), ok_cov, nleft, time.time() - t0), flush=True)
    if cov_only:
        sys.exit(0 if ok_cov else 1)
    idx = [i for i in range(n) if fl[i] == 1]
    worstk = int(sys.argv[sys.argv.index('--worst') + 1]) if '--worst' in sys.argv else 0
    if sample or worstk or '--near' in sys.argv:
        random.seed(seed)
        lbs = z['lb']
        pick = set(sorted(idx, key=lambda i: lbs[i])[:worstk]) if worstk else set()
        rest = [i for i in idx if i not in pick]
        pick |= set(random.sample(rest, min(sample, len(rest)))) if sample else set()
        if '--near' in sys.argv:
            dist = float(sys.argv[sys.argv.index('--near') + 1])
            zc = json.load(open(os.path.join(here, 'N_box32.json')))
            c0 = [(Fraction(zc['lo'][k]) + Fraction(zc['hi'][k])) / 2 for k in range(3)]
            pick |= {i for i in idx if max((abs((Fraction(lo[i][k]) + Fraction(hi[i][k])) / 2 - c0[k]) for k in range(3))) <= Fraction(dist)}
        idx = sorted(pick)
    t1 = time.time()
    worst = None
    refined = 0
    failed = []
    for cnt, i in enumerate(idx):
        stack = [([Fraction(v) for v in lo[i]], [Fraction(v) for v in hi[i]], 0)]
        while stack:
            l_, h_, dep = stack.pop()
            lb = lower_bound(spec, l_, h_, RMAXI)
            if lb is not None and lb > 0:
                worst = lb if worst is None else min(worst, lb)
                continue
            if dep >= 8:
                failed.append((i, l_, h_, lb))
                continue
            refined += 1
            k = max(range(3), key=lambda k: (h_[k] - l_[k]) / (Fraction(1, 64) if k == 0 else Fraction(1, 32)))
            m = (l_[k] + h_[k]) / 2
            a = list(h_)
            a[k] = m
            b = list(l_)
            b[k] = m
            stack += [(l_, a, dep + 1), (b, h_, dep + 1)]
        if (cnt + 1) % 200 == 0:
            el = time.time() - t1
            print('  %d / %d boxes replayed, %.1f ms per box, refinements %d, failures %d, min replay lb %.3e' % (cnt + 1, len(idx), 1000 * el / (cnt + 1), refined, len(failed), float(worst) if worst is not None else float('nan')), flush=True)
    el = time.time() - t1
    print('REPLAY %s: %d boxes (%s), all > 0: %s, refinements %d, failures %d, min replay lower bound %.6e, %.2f ms per box, %.0f s' % (path, len(idx), 'sample' if sample else 'all', len(failed) == 0, refined, len(failed), float(worst) if worst is not None else float('nan'), 1000 * el / max(1, len(idx)), el), flush=True)
    for f in failed[:10]:
        print('  FAILED box', f[0], [float(v) for v in f[1]], [float(v) for v in f[2]], 'lb', f[3])
