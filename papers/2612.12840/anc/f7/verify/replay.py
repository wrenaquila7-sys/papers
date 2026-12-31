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

class Tab:

    def __init__(self, numer, denom, inv_dth, inv_ds, kind):
        if kind == 'odd':
            assert all((r[0] == 0 for r in numer))
            full = [[-v for v in reversed(r[1:])] + list(r) for r in numer]
            self.j0 = len(numer[0]) - 1
        else:
            full = [list(r) for r in numer]
            self.j0 = (len(numer[0]) - 1) // 2
        assert all((full[i][j] <= full[i][j + 1] for i in range(len(full)) for j in range(len(full[0]) - 1))), 'table not monotone'
        if kind == 'odd':
            assert all((full[i][j] == -full[i][len(full[0]) - 1 - j] for i in range(len(full)) for j in range(len(full[0]))))
        assert ONE % denom == 0
        self.g = [[v * (ONE // denom) for v in r] for r in full]
        self.NT, self.M = (len(full), len(full[0]))
        self.idt, self.ids = (inv_dth, inv_ds)

    def _cells(self, th, s):
        u = th * self.idt
        w = s * self.ids + self.j0
        clip = u.l < 0 or u.h > (self.NT - 1) * ONE or w.l < 0 or (w.h > (self.M - 1) * ONE)
        ul = min(max(u.l, 0), (self.NT - 1) * ONE)
        uh = min(max(u.h, 0), (self.NT - 1) * ONE)
        wl = min(max(w.l, 0), (self.M - 1) * ONE)
        wh = min(max(w.h, 0), (self.M - 1) * ONE)
        i0 = min(ul // ONE, self.NT - 2)
        i1 = min(uh // ONE, self.NT - 2)
        j0 = min(wl // ONE, self.M - 2)
        j1 = min(wh // ONE, self.M - 2)
        return (I(ul, uh), I(wl, wh), i0, i1, j0, j1, clip)

    def value(self, th, s):
        u, w, i0, i1, j0, j1, clip = self._cells(th, s)
        vals = [self.g[i][j] for i in range(i0, i1 + 2) for j in range(j0, j1 + 2)]
        out = I(min(vals), max(vals))
        if i1 - i0 <= 1 and j1 - j0 <= 1:
            g = self.g
            lo_ = None
            hi_ = None
            for i in range(i0, i1 + 1):
                for j in range(j0, j1 + 1):
                    ft = u - I(i * ONE, i * ONE)
                    fs = w - I(j * ONE, j * ONE)
                    ft = I(max(ft.l, 0), max(min(ft.h, ONE), max(ft.l, 0)))
                    fs = I(max(fs.l, 0), max(min(fs.h, ONE), max(fs.l, 0)))
                    ft = I(min(ft.l, ONE), min(ft.h, ONE))
                    fs = I(min(fs.l, ONE), min(fs.h, ONE))
                    g00, g10, g01, g11 = (g[i][j], g[i + 1][j], g[i][j + 1], g[i + 1][j + 1])
                    b = I(g00, g00) + ft * I(g10 - g00, g10 - g00) + fs * I(g01 - g00, g01 - g00) + ft * fs * I(g11 - g10 - g01 + g00, g11 - g10 - g01 + g00)
                    cl, ch = (min(g00, g10, g01, g11), max(g00, g10, g01, g11))
                    bl, bh = (max(b.l, cl), min(b.h, ch))
                    lo_ = bl if lo_ is None else min(lo_, bl)
                    hi_ = bh if hi_ is None else max(hi_, bh)
            out = I(max(out.l, lo_), min(out.h, hi_))
        return out

    def slopes(self, th, s):
        u, w, i0, i1, j0, j1, clip = self._cells(th, s)
        g = self.g
        st = [(g[i + 1][j] - g[i][j]) * self.idt for i in range(i0, i1 + 1) for j in range(j0, j1 + 2)]
        ss = [(g[i][j + 1] - g[i][j]) * self.ids for i in range(i0, i1 + 2) for j in range(j0, j1 + 1)]
        if clip:
            st.append(0)
            ss.append(0)
        return (I(min(st), max(st)), I(min(ss), max(ss)))

    def F(self, th, s, sign):
        if isinstance(th, D):
            sp = s * sign
            v = self.value(th.v, sp.v)
            Ht, Hs = self.slopes(th.v, sp.v)
            out = D(v, [Ht * a + Hs * b for a, b in zip(th.g, sp.g)])
            return out * sign
        sp = s * sign
        return self.value(th, sp) * sign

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

def load(kind, arg, here):
    import os
    path = arg if os.path.isabs(arg) else os.path.join(here, arg)
    d = json.load(open(path))
    inv = lambda x: int(round(1 / x))
    if kind == 'bip':
        TE = Tab(d['GE_numerators'], d['denominator'], inv(d['dtheta']), inv(d['ds']), 'odd')
        TP = Tab(d['GP_numerators'], d['denominator'], inv(d['dtheta']), inv(d['ds']), 'odd')
        s5 = I(isqrt(5 * ONE * ONE), isqrt(5 * ONE * ONE) + 1)
        lamP = 3 - s5
        lamE = (5 - s5) / 3
        c0 = (5 - s5 * 2).sqrt() - PI * (43 - s5 * 11) / 15
        return dict(lam=[lamP, lamE, lamE], c=c0, tab=[TE, TP, TP], sign=[1, 1, 1])
    t = int(kind.split(':')[1])
    tabs = {int(k): Tab(tb['numerators'], tb['denominator'], tb['inv_dtheta'], tb['inv_ds'], tb['kind']) for k, tb in d['tables'].items()}
    tri = d['triangles'][t]
    terms = d['terms'][t]
    lam = [I.frac(Fraction(d['lam_num'][v], d['lam_den'])) for v in tri]
    c = I.frac(Fraction(d['c_num'][t], d['c_den']))
    return dict(lam=lam, c=c, tab=[tabs[terms[k]['table']] for k in range(3)], sign=[terms[k]['sign'] if terms[k]['kind'] == 'gen' else 1 for k in range(3)])

def coverage(los, his):
    SH = 48

    def toint(v):
        q = Fraction(v) * (1 << SH)
        assert q.denominator == 1, 'box corner not dyadic enough'
        return int(q)
    cellw = [(1 << SH) // 16, (1 << SH) // 32, (1 << SH) // 32]
    B = []
    for lo, hi in zip(los, his):
        b = tuple((toint(lo[k]) for k in range(3))) + tuple((toint(hi[k]) for k in range(3)))
        assert all((b[k] < b[3 + k] for k in range(3)))
        B.append(b)
    assert len(set(B)) == len(B), 'duplicate box'
    cells = {}
    for n, b in enumerate(B):
        key = tuple((b[k] // cellw[k] for k in range(3)))
        assert all((b[3 + k] <= (key[k] + 1) * cellw[k] for k in range(3))), 'box crosses an initial cell'
        cells.setdefault(key, []).append(n)
    if len(cells) != 21 * 32 * 32 or any((not (0 <= k[0] < 21 and 0 <= k[1] < 32 and (0 <= k[2] < 32)) for k in cells)):
        return (False, len(cells))
    stack = [(tuple((k[i] * cellw[i] for i in range(3))) + tuple(((k[i] + 1) * cellw[i] for i in range(3))), idx) for k, idx in cells.items()]
    while stack:
        reg, idx = stack.pop()
        if len(idx) == 1 and B[idx[0]] == reg:
            continue
        done = False
        for d in range(3):
            w = reg[3 + d] - reg[d]
            if w % 2:
                continue
            mid = reg[d] + w // 2
            L, Rr, ok = ([], [], True)
            for n in idx:
                b = B[n]
                if b[3 + d] <= mid:
                    L.append(n)
                elif b[d] >= mid:
                    Rr.append(n)
                else:
                    ok = False
                    break
            if ok and L and Rr:
                r1 = list(reg)
                r1[3 + d] = mid
                r2 = list(reg)
                r2[d] = mid
                stack.append((tuple(r1), L))
                stack.append((tuple(r2), Rr))
                done = True
                break
        if not done:
            return (False, len(idx))
    return (True, 0)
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
    RMAXI = PI * 747 / 1800
    lo, hi, fl = (z['lo'], z['hi'], z['flag'])
    n = len(lo)
    t0 = time.time()
    for i in range(n):
        if fl[i] == 0:
            assert Fraction(lo[i][0]) > Fraction(RMAXI.h, ONE), 'dropped box not outside R > RMAX'
    if any((f == 2 for f in fl)):
        nb = json.load(open(os.path.join(here, 'N_box.json')))
        for i in range(n):
            if fl[i] == 2:
                assert all((Fraction(lo[i][k]) >= Fraction(nb['lo'][k]) and Fraction(hi[i][k]) <= Fraction(nb['hi'][k]) for k in range(3)))
    ok_cov, nleft = coverage(lo, hi) if '--no-coverage' not in sys.argv else (None, -1)
    print('replay %s (%s %s): %d boxes; flags 0/1/2 = %d/%d/%d; exact tiling of the 21x32x32 grid (bisection-tree reconstruction): %s (%d unresolved) | %.1f s' % (path, kind, arg, n, fl.count(0), fl.count(1), fl.count(2), ok_cov, nleft, time.time() - t0), flush=True)
    if cov_only:
        sys.exit(0 if ok_cov else 1)
    idx = [i for i in range(n) if fl[i] == 1]
    worstk = int(sys.argv[sys.argv.index('--worst') + 1]) if '--worst' in sys.argv else 0
    if sample or worstk:
        random.seed(seed)
        lbs = z['lb']
        pick = set(sorted(idx, key=lambda i: lbs[i])[:worstk]) if worstk else set()
        rest = [i for i in idx if i not in pick]
        pick |= set(random.sample(rest, min(sample, len(rest)))) if sample else set()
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
            k = max(range(3), key=lambda k: (h_[k] - l_[k]) / (Fraction(1, 16) if k == 0 else Fraction(1, 32)))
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
