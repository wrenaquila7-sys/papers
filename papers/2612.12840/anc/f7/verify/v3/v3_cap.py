import numpy as np
from ia import IV, PI, HALF_PI, sin, cos

def b(R):
    sR, cR = (sin(R), cos(R))
    cr = (6.0 - cR) / 7.0
    return (PI * sR.sqr() / cR + (cr.sqr().recip() - 1.0) * (PI * 7.0)) / 3.0
VSTAR = (5.0 - IV(np.float64(5.0)).sqrt() * 2.0).sqrt() * 10.0
RMAX = PI * 747.0 / 1800.0
EPS = 0.01
lo, hi = (float(RMAX.lo), float((HALF_PI - EPS).lo))
stack = [(lo, hi)]
n = 0
minlb = np.inf
while stack:
    a, c = stack.pop()
    n += 1
    v = b(IV(np.array([a]), np.array([c])))
    if v.lo[0] > VSTAR.hi:
        minlb = min(minlb, v.lo[0])
        continue
    assert c - a > 1e-12, 'V3 FAILED near R = %.15g' % a
    m = 0.5 * (a + c)
    stack += [(a, m), (m, c)]
tail = PI * sin(IV(np.float64(hi))).sqr() / cos(IV(np.float64(hi))) / 3.0 + PI * (IV(np.float64(91.0)) / 108.0)
print('V3 part 1: b(R) > V* on [%.17g, %.17g] (RMAX_lo = lower bound of 747 pi/1800; upper end below pi/2 - 0.01): %d intervals, min lower bound of b %.9f vs V*_hi %.12f (margin %.3e)' % (lo, hi, n, minlb, VSTAR.hi, minlb - VSTAR.hi))
print('V3 part 2: on [pi/2 - 0.01, pi/2): b >= T1(pi/2 - 0.01) + 7 pi 13/108 >= %.6f > V* : %s' % (tail.lo, bool(tail.lo > VSTAR.hi)))
assert tail.lo > VSTAR.hi
print('V3 HOLDS: every R >= 74.7 deg gives b(R) > 10 tan 36 deg; hence V <= V* forces every Delaunay circumradius < 74.7 deg.')
