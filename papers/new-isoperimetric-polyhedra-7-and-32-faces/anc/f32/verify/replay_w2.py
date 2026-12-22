import sys, os, json, time
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
import importlib.util
_sp = importlib.util.spec_from_file_location('replay32', os.path.join(HERE, 'replay32.py'))
_argv = sys.argv
sys.argv = ['replay32']
R32 = importlib.util.module_from_spec(_sp)
_sp.loader.exec_module(R32)
sys.argv = _argv
I, ONE, PI, HALFPI, isin, icos, iatan, fdiv, cdiv = (R32.I, R32.ONE, R32.PI, R32.HALFPI, R32.isin, R32.icos, R32.iatan, R32.fdiv, R32.cdiv)
IDX = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
POS = {}
for n_, (i_, j_) in enumerate(IDX):
    POS[i_, j_] = n_
    POS[j_, i_] = n_
Z = I(0, 0)

class D2:
    __slots__ = ('v', 'g', 'h')

    def __init__(self, v, g, h):
        self.v, self.g, self.h = (v, g, h)

    @staticmethod
    def const(x):
        x = x if isinstance(x, I) else I.frac(x)
        return D2(x, [Z] * 3, [Z] * 6)

    @staticmethod
    def var(X, k):
        return D2(X, [I(ONE, ONE) if j == k else Z for j in range(3)], [Z] * 6)

    def __add__(a, b):
        if not isinstance(b, D2):
            b = D2.const(b)
        return D2(a.v + b.v, [x + y for x, y in zip(a.g, b.g)], [x + y for x, y in zip(a.h, b.h)])
    __radd__ = __add__

    def __neg__(a):
        return D2(-a.v, [-x for x in a.g], [-x for x in a.h])

    def __sub__(a, b):
        return a + -(b if isinstance(b, D2) else D2.const(b))

    def __rsub__(a, b):
        return D2.const(b) - a

    def __mul__(a, b):
        if not isinstance(b, D2):
            b = b if isinstance(b, I) else I.frac(b)
            return D2(a.v * b, [x * b for x in a.g], [x * b for x in a.h])
        h = [a.h[n] * b.v + b.h[n] * a.v + a.g[i] * b.g[j] + a.g[j] * b.g[i] for n, (i, j) in enumerate(IDX)]
        return D2(a.v * b.v, [x * b.v + y * a.v for x, y in zip(a.g, b.g)], h)
    __rmul__ = __mul__

    def unary(a, f0, f1, f2):
        return D2(f0, [f1 * x for x in a.g], [f2 * (a.g[i] * a.g[j]) + f1 * a.h[n] for n, (i, j) in enumerate(IDX)])

    def recip(a):
        r = a.v.inv()
        if r is None:
            raise ZeroDivisionError
        r2 = r.sq()
        return a.unary(r, -r2, r2 * r * 2)

    def __truediv__(a, b):
        if not isinstance(b, D2):
            b = b if isinstance(b, I) else I.frac(b)
            r = b.inv()
            return D2(a.v * r, [x * r for x in a.g], [x * r for x in a.h])
        return a * b.recip()

    def __rtruediv__(a, b):
        return D2.const(b) * a.recip()

def d2sin(a):
    s, c = (isin(a.v), icos(a.v))
    return a.unary(s, c, -s)

def d2cos(a):
    s, c = (isin(a.v), icos(a.v))
    return a.unary(c, -s, -c)

def d2sq(a):
    return a.unary(a.v.sq(), a.v * 2, I(2 * ONE, 2 * ONE))

def d2sqrt(a):
    s = a.v.sqrt()
    d1 = (s * 2).inv()
    d2 = -(a.v * s * 4).inv()
    return a.unary(s, d1, d2)

def d2atan(a):
    d = (1 + a.v.sq()).inv()
    return a.unary(iatan(a.v), d, -(a.v * d.sq() * 2))

def z0_from_definitions():
    A = PI * 2 / 5
    B = PI / 3
    C = B
    cosa = (icos(A) + icos(B) * icos(C)) / (isin(B) * isin(C))
    ta = ((1 - cosa) / (1 + cosa)).sqrt()
    S2 = (A + B + C) / 2
    tR = ta / icos(S2 - A)
    R0 = iatan(tR)
    sR0 = tR / (1 + tR.sq()).sqrt()
    sa2 = ta / (1 + ta.sq()).sqrt()
    w = sa2 / sR0
    hA = iatan(w / (1 - w.sq()).sqrt())
    x0 = hA / PI
    return (R0, x0, ta, tR)

def parts(R, X, Y, tabs, cons_lam):
    hA = X * PI
    oneX = 1 - X
    hB = oneX * Y * PI
    hC = oneX * (1 - Y) * PI
    sR, cR = (d2sin(R), d2cos(R))
    tau_sum = None
    ph = []
    ths = []
    for h in (hA, hB, hC):
        assert h.v.h < I.frac(Fraction(12, 10)).l, 'phi branch: h must be < 1.2 near T0'
        v, u = (d2sin(h), d2cos(h))
        ph.append(d2atan(cR * v / u))
        sig = sR * v
        ce2 = 1 - d2sq(sig)
        ce = d2sqrt(ce2)
        t = sig / ce
        ths.append((d2atan(t).v * 2, (sR / cR * (u / ce)).v))
        term = u * v / ce2
        tau_sum = term if tau_sum is None else tau_sum + term
    tau = d2sq(sR) / cR * tau_sum / 3
    L = tau
    for k in range(3):
        alpha = D2.const(PI) - ph[(k + 1) % 3] - ph[(k + 2) % 3]
        L = L - alpha * cons_lam[k]
    return (L, ths)

def tables_zero(tab, th, s):
    u, w, i0, i1, j0, j1, clip = tab._cells(th, s)
    if clip:
        return False
    return all((tab.g[i][j] == 0 for i in range(i0, i1 + 2) for j in range(j0, j1 + 2)))

def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    chunk, nchunk = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 and (not sys.argv[2].startswith('--')) else (0, 1)
    zero_only = '--zero-only' in sys.argv
    spec = R32.load('f32', 'k1', HERE)
    ms, l5, l6 = spec['consts']
    lam = spec['lam']
    nb = json.load(open(os.path.join(HERE, 'N_box32.json')))
    Nlo = [Fraction(v) for v in nb['lo']]
    Nhi = [Fraction(v) for v in nb['hi']]
    R0, x0, ta, tR = z0_from_definitions()
    z0 = [R0, x0]
    f = lambda x: (float(Fraction(x.l, ONE)), float(Fraction(x.h, ONE)))
    inside = all((Fraction(z0[k].l, ONE) > Nlo[k] and Fraction(z0[k].h, ONE) < Nhi[k] for k in range(2))) and Nlo[2] < Fraction(1, 2) < Nhi[2]
    print('z0 from definitions (tan R0 = t_a / cos(S - A)): R0 in [%.17g, %.17g], x0 in [%.17g, %.17g], y0 = 1/2; t_a in [%.17g, %.17g]' % (f(R0) + f(x0) + f(ta)))
    print('N = [%s] x [%s] x [%s]; z0 in the interior of N: %s' % (tuple(('%.17g, %.17g' % (float(Nlo[k]), float(Nhi[k])) for k in range(3))) + (inside,)), flush=True)
    assert inside
    Zp = [D2.var(R0, 0), D2.var(x0, 1), D2.var(I.frac(Fraction(1, 2)), 2)]
    L0, _ = parts(*Zp, spec['tab'], lam)
    S0 = L0.v - spec['c']
    print('consistency at z0: slack in [%.3e, %.3e]; grad enclosures %s' % (f(S0) + (str([tuple(('%.2e' % v for v in f(g))) for g in L0.g]),)), flush=True)
    n_all = K ** 3
    a = chunk * n_all // nchunk
    b = (chunk + 1) * n_all // nchunk
    t0 = time.time()
    nz = 0
    npd = 0
    bad = []
    mins = [None, None, None]
    for idx in range(a, b):
        i, rem = divmod(idx, K * K)
        j, k = divmod(rem, K)
        lo = [Nlo[0] + (Nhi[0] - Nlo[0]) * i / K, Nlo[1] + (Nhi[1] - Nlo[1]) * j / K, Nlo[2] + (Nhi[2] - Nlo[2]) * k / K]
        hi = [Nlo[0] + (Nhi[0] - Nlo[0]) * (i + 1) / K, Nlo[1] + (Nhi[1] - Nlo[1]) * (j + 1) / K, Nlo[2] + (Nhi[2] - Nlo[2]) * (k + 1) / K]
        Bx = [I(fdiv(lo[c].numerator * ONE, lo[c].denominator), cdiv(hi[c].numerator * ONE, hi[c].denominator)) for c in range(3)]
        Zb = [D2.var(Bx[c], c) for c in range(3)]
        L, ths = parts(*Zb, spec['tab'], lam)
        zero = all((tables_zero(spec['tab'][e], ths[e][0], ths[e][1]) for e in range(3)))
        nz += zero
        if zero_only:
            if not zero:
                bad.append((idx, 'tables'))
            continue
        H = L.h
        h = lambda p, q: H[POS[p, q]]
        m1 = h(0, 0)
        m2 = h(0, 0) * h(1, 1) - h(0, 1).sq()
        m3 = h(0, 0) * (h(1, 1) * h(2, 2) - h(1, 2).sq()) - h(0, 1) * (h(0, 1) * h(2, 2) - h(1, 2) * h(0, 2)) + h(0, 2) * (h(0, 1) * h(1, 2) - h(1, 1) * h(0, 2))
        pd = m1.l > 0 and m2.l > 0 and (m3.l > 0)
        npd += pd
        for c, m in enumerate((m1, m2, m3)):
            mins[c] = m.l if mins[c] is None else min(mins[c], m.l)
        if not (zero and pd):
            bad.append((idx, 'tables' if not zero else 'pd', [float(Fraction(m.l, ONE)) for m in (m1, m2, m3)]))
        if (idx - a + 1) % 500 == 0:
            print('  %d / %d sub-boxes, %.1f ms each, tables vanish %d, PD %d, failures %d' % (idx - a + 1, b - a, 1000 * (time.time() - t0) / (idx - a + 1), nz, npd, len(bad)), flush=True)
    el = time.time() - t0
    res = dict(K=K, chunk=chunk, nchunk=nchunk, range=[a, b], n=b - a, tables_vanish=nz, pd=None if zero_only else npd, failures=len(bad), min_minors=None if zero_only else [float(Fraction(m, ONE)) for m in mins], seconds=el)
    print('W2-REPLAY %s' % json.dumps(res), flush=True)
    for x in bad[:10]:
        print('  FAILED', x)
if __name__ == '__main__':
    main()
