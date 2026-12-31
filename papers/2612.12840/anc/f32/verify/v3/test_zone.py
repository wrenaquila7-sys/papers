import sys, os, math, numpy as np, mpmath as mp
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ia
mp.mp.dps = 50
a, b = (1.5707963267948, 1.570796326794994)
xs = []
x = a
while x <= b:
    xs.append(x)
    x = float(np.nextafter(x, 2.0))
nz = len(xs)
lo = a
hi = b
for _ in range(3000):
    lo = float(np.nextafter(lo, 0.0))
    hi = float(np.nextafter(hi, 4.0))
    xs += [lo, hi]
X = np.array(xs)
S = ia.sin(X)
C = ia.cos(X)
bad = 0
for i, x in enumerate(xs):
    s, c = (mp.sin(mp.mpf(x)), mp.cos(mp.mpf(x)))
    bad += not (mp.mpf(float(S.lo[i])) <= s <= mp.mpf(float(S.hi[i]))) + (not mp.mpf(float(C.lo[i])) <= c <= mp.mpf(float(C.hi[i])))
print('(1) %d zone floats + 6000 neighbours: sin/cos enclosure failures %d; inverted outputs %d' % (nz, bad, int(np.sum(S.lo > S.hi) + np.sum(C.lo > C.hi))))
rb = 0
for n in range(41):
    r = ia._recip_fact(n)
    rb += not Fraction(float(r.lo)) <= Fraction(1, math.factorial(n)) <= Fraction(float(r.hi))
print('(2) _recip_fact n = 0..40: enclosure failures %d' % rb)
assert bad == 0 and rb == 0
print('ZONE TESTS PASS')
