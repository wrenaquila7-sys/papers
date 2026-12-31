import numpy as np
from fractions import Fraction
from ia import IV, PI, HALF_PI, sin, cos, _dn, _up
from consts32 import LAM5, LAM6, MSTAR
from certs32 import load_all
specs, meta = load_all()
K = meta['KAPPA']
l5 = IV(np.float64(LAM5.lo[0]), np.float64(LAM5.hi[0]))
l6 = IV(np.float64(LAM6.lo[0]), np.float64(LAM6.hi[0]))
ms = IV(np.float64(MSTAR.lo[0]), np.float64(MSTAR.hi[0]))
f = lambda v: '[%.12g, %.12g]' % (float(v.lo), float(v.hi))
lo_w = PI * l6 / 3.0
hi_w = PI * l5 / 3.0
a = (K - PI * l5 * 2.0) / 5.0 + PI * l6 / 3.0
b = PI * (l5 - l6) * 2.0
c = PI * l6 * 4.0 - K * 12.0
checks = [('pi lam6/3 < kappa', float(lo_w.hi) < float(K.lo), '%s < %s' % (f(lo_w), f(K))), ('kappa < pi lam5/3', float(K.hi) < float(hi_w.lo), '%s < %s' % (f(K), f(hi_w))), ('lam5 > lam6', float(l5.lo) > float(l6.hi), '%s > %s' % (f(l5), f(l6))), ('a < 0', float(a.hi) < 0, f(a)), ('b > 0', float(b.lo) > 0, f(b)), ('5a + b > 0', float((a * 5.0 + b).lo) > 0, f(a * 5.0 + b)), ('6a + b < 0', float((a * 6.0 + b).hi) < 0, f(a * 6.0 + b)), ('C(12, 60) contains 0', float((a * 60.0 + b * 12.0 + c).lo) <= 0 <= float((a * 60.0 + b * 12.0 + c).hi), f(a * 60.0 + b * 12.0 + c))]
for nm, ok, txt in checks:
    print('W3 %-22s %s   %s' % (nm, 'HOLDS' if ok else 'FAILS', txt))
print('   kappa string in the file: %s ; window margins: kappa - pi lam6/3 >= %.3e, pi lam5/3 - kappa >= %.3e' % (meta['kappa_str'], float(K.lo) - float(lo_w.hi), float(hi_w.lo) - float(K.hi)))
assert all((ok for _, ok, _ in checks))

def b32(R):
    sR, cR = (sin(R), cos(R))
    cr = (31.0 - cR) / 32.0
    return (PI * sR.sqr() / cR + (cr.sqr().recip() - 1.0) * (PI * 32.0)) / 3.0
V32 = ms * 60.0
RMAX = PI * 451.0 / 1800.0
EPS = 0.01
lo, hi = (float(RMAX.lo), float((HALF_PI - EPS).lo))
stack = [(lo, hi)]
n = 0
minlb = np.inf
minat = None
while stack:
    x, y = stack.pop()
    n += 1
    v = b32(IV(np.array([x]), np.array([y])))
    if v.lo[0] > V32.hi:
        if v.lo[0] < minlb:
            minlb, minat = (v.lo[0], x)
        continue
    assert y - x > 1e-13, 'W4 FAILED near R = %.15g' % x
    m = 0.5 * (x + y)
    stack += [(x, m), (m, y)]
T2min = PI * 32.0 / 3.0 * (IV(np.float64(32.0)) / 31.0).sqr() - PI * 32.0 / 3.0
tail = PI * sin(IV(np.float64(hi))).sqr() / cos(IV(np.float64(hi))) / 3.0 + T2min
print('W4 part 1: b32(R) > V32 on [%.17g, %.17g]: %d intervals; min lower bound %.10f at R = %.6f vs V32_hi %.12f (margin %.3e)' % (lo, hi, n, minlb, minat, float(V32.hi), minlb - float(V32.hi)))
print('W4 part 2: on [pi/2 - 0.01, pi/2): b32 >= T1(pi/2 - 0.01) + (32 pi/3)((32/31)^2 - 1) >= %.4f > V32: %s' % (float(tail.lo), bool(tail.lo > V32.hi)))
print("   (RMAX_lo = %.17g rad < 45.1 deg, so the interval starts at or below the certificate's RMAX; the left end R = RMAX itself is included)" % lo)
assert tail.lo > V32.hi
print('W3 and W4 HOLD.')
