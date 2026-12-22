import json, sympy as sp, numpy as np
from fractions import Fraction
from ia import IV, PI
from certs import frac_iv
x = sp.Symbol('x')
s5 = sp.sqrt(5)
lamP, lamE = (3 - s5, (5 - s5) / 3)
c0 = sp.sqrt(5 - 2 * s5) - sp.pi * (43 - 11 * s5) / 15
e = sp.expand(10 * c0 + 2 * sp.pi * (5 * lamE + 2 * lamP))
pi_coeff = sp.simplify(e.coeff(sp.pi))
rest = sp.simplify(e - pi_coeff * sp.pi)
print('bipyramid: 10 c0 + 2 pi (5 lamE + 2 lamP) = (%s) pi + %s ; pi-coefficient zero: %s ; rest - 10 tan(pi/5) zero (minpoly): %s' % (pi_coeff, rest, pi_coeff == 0, sp.minimal_polynomial(rest - 10 * sp.tan(sp.pi / 5), x) == x))
VSTAR = (5.0 - IV(np.float64(5.0)).sqrt() * 2.0).sqrt() * 10.0
print('V* in [%.17g, %.17g]' % (VSTAR.lo, VSTAR.hi))
for g in (1, 2, 3, 4):
    d = json.load(open('exact_g%d.json' % g))
    sc = sum((Fraction(n, d['c_den']) for n in d['c_num']))
    sl = sum((Fraction(n, d['lam_den']) for n in d['lam_num']))
    bnd = frac_iv(sc) + PI * frac_iv(sl) * 2.0
    print('exact_g%d (degrees %s): sum c = %s/2^60, sum lam = %s/2^60; bound in [%.12f, %.12f]; bound - V* >= %.6f > 0: %s' % (g, sorted(d['graph_degrees']), int(sc * 2 ** 60), int(sl * 2 ** 60), bnd.lo, bnd.hi, bnd.lo - VSTAR.hi, bool(bnd.lo > VSTAR.hi)))
