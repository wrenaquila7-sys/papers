import os, sys, json
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
import importlib.util
_sp = importlib.util.spec_from_file_location('replay32', os.path.join(HERE, 'replay32.py'))
_argv = sys.argv
sys.argv = ['replay32']
R32 = importlib.util.module_from_spec(_sp)
_sp.loader.exec_module(R32)
sys.argv = _argv
I, ONE, PI, HALFPI, isin, icos, fdiv, cdiv = (R32.I, R32.ONE, R32.PI, R32.HALFPI, R32.isin, R32.icos, R32.fdiv, R32.cdiv)
ms, l5, l6 = R32.constants()
d = json.load(open(os.path.join(HERE, '..', 'cert32_C.json')))
kd = Fraction(d['kappa'])
kf = Fraction(float(d['kappa']))
K = I(fdiv(min(kd, kf).numerator * ONE, min(kd, kf).denominator) - 1, cdiv(max(kd, kf).numerator * ONE, max(kd, kf).denominator) + 1)
F = lambda x: '[%.15g, %.15g]' % (float(Fraction(x.l, ONE)), float(Fraction(x.h, ONE)))
lo_w = PI * l6 / 3
hi_w = PI * l5 / 3
a = (K - PI * l5 * 2) / 5 + PI * l6 / 3
b = PI * (l5 - l6) * 2
c = PI * l6 * 4 - K * 12
fa, fb = (a * 5 + b, a * 6 + b)
C1260 = a * 60 + b * 12 + c
ov = lambda x, y: x.l <= y.h and y.l <= x.h
checks = [('pi lam6/3 < kappa', lo_w.h < K.l, '%s < %s' % (F(lo_w), F(K))), ('kappa < pi lam5/3', K.h < hi_w.l, '%s < %s' % (F(K), F(hi_w))), ('lam5 > lam6', l5.l > l6.h, '%s > %s' % (F(l5), F(l6))), ('a < 0', a.h < 0, F(a)), ('b > 0', b.l > 0, F(b)), ('5a + b > 0', fa.l > 0, F(fa)), ('6a + b < 0', fb.h < 0, F(fb)), ('C(12, 60) encloses 0', C1260.l <= 0 <= C1260.h, F(C1260)), ('5a + b = kappa - pi lam6/3 (overlap)', ov(fa, K - lo_w), F(K - lo_w)), ('6a + b = (6 kappa - 2 pi lam5)/5 (overlap)', ov(fb, (K * 6 - PI * l5 * 2) / 5), F((K * 6 - PI * l5 * 2) / 5))]
for nm, ok, txt in checks:
    print('W3-REPLAY %-42s %s  %s' % (nm, 'HOLDS' if ok else 'FAILS', txt))
assert all((ok for _, ok, _ in checks))

def b32(Rl, Rh):
    R = I(Rl, Rh)
    sR, cR = (isin(R), icos(R))
    cr = (31 - cR) / 32
    return (PI * sR.sq() / cR + (cr.sq().inv() - I(ONE, ONE)) * (PI * 32)) / 3
V32 = ms * 60
RMAX = PI * 451 / 1800
lo = RMAX.l
hi = (HALFPI - I.frac(Fraction(1, 1000))).l
stack = [(lo, hi)]
n = 0
minlb = None
minat = None
while stack:
    x, y = stack.pop()
    n += 1
    v = b32(x, y)
    if v.l > V32.h:
        if minlb is None or v.l < minlb:
            minlb, minat = (v.l, x)
        continue
    assert y - x > ONE >> 60, 'W4 replay FAILED near R = %r' % float(Fraction(x, ONE))
    m = (x + y) // 2
    stack += [(x, m), (m, y)]
T2min = PI * 32 / 3 * (I.frac(Fraction(32 * 32, 31 * 31)) - I(ONE, ONE))
tl = b32(hi, hi).l
T1 = PI * isin(I(hi, hi)).sq() / icos(I(hi, hi)) / 3
tail = T1 + T2min
print('W4-REPLAY part 1: b32 > V32 on [%.17g, %.17g] (RMAX_lo = lower end of 451 pi/1800): %d intervals; min lower bound %.10f at R = %.6f; V32 in %s; margin %.3e' % (float(Fraction(lo, ONE)), float(Fraction(hi, ONE)), n, float(Fraction(minlb, ONE)), float(Fraction(minat, ONE)), F(V32), float(Fraction(minlb - V32.h, ONE))))
print('W4-REPLAY part 2: on [pi/2 - 1/1000, pi/2): b32 >= T1(pi/2 - 1/1000) + (32 pi/3)((32/31)^2 - 1) >= %.4f > V32: %s' % (float(Fraction(tail.l, ONE)), tail.l > V32.h))
assert tail.l > V32.h
print('W3 and W4 REPLAY HOLD (constants from definitions: m* %s, lam5 %s, lam6 %s; kappa %s)' % (F(ms), F(l5), F(l6), F(K)))
