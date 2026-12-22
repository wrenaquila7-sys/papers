import numpy as np
from ia import IV, J, PI, HALF_PI, jsin, jcos, atan as iatan, sin as isin, cos as icos
from fractions import Fraction

def tau_angles(A, B, C):

    def cside(X, Y, Z):
        return (jcos(X) + jcos(Y) * jcos(Z)) / (jsin(Y) * jsin(Z))

    def th(cx):
        return ((1.0 - cx) / (1.0 + cx)).sqrt()

    def K(t, u, al):
        return (t * u * 2.0 - (t.sqr() + u.sqr()) * jcos(al)) / (jsin(al) * 2.0)
    ta, tb, tc = (th(cside(A, B, C)), th(cside(B, C, A)), th(cside(C, A, B)))
    return ((K(tb, tc, A) + K(tc, ta, B) + K(ta, tb, C)) / 3.0, (ta, tb, tc))
A0 = PI * 2.0 / 5.0
B0 = PI / 3.0
Jv = [J.var(IV(np.atleast_1d(X.lo), np.atleast_1d(X.hi)), k, 3, 1) for k, X in enumerate((A0, B0, B0))]
TAU, (TA, TB, TC) = tau_angles(*Jv)
MSTAR = TAU.v
LAM5 = TAU.g[0]
LAM6 = TAU.g[1]
LAM6C = TAU.g[2]
ta, tb = (TA.v, TB.v)
cA = icos(IV(A0.lo, A0.hi))
sA = isin(IV(A0.lo, A0.hi))
rho = ((tb.sqr() * 2.0 - tb.sqr() * cA * 2.0) / sA.sqr()).sqrt()
R0 = iatan(rho)
sR0 = rho / (1.0 + rho.sqr()).sqrt()
s_half_a = ta / (1.0 + ta.sqr()).sqrt()
w = s_half_a / sR0
hA0 = iatan(w / (1.0 - w.sqr()).sqrt())
X0 = hA0 / PI
KAPPA_STR = None

def report():
    f = lambda v: '[%.17g, %.17g] (width %.1e)' % (float(v.lo[0]), float(v.hi[0]), float(v.hi[0] - v.lo[0]))
    print('m*   =', f(MSTAR))
    print('lam5 =', f(LAM5))
    print('lam6 =', f(LAM6), ' (from C:', f(LAM6C), ')')
    print('T0 circle coordinates: R0 =', f(R0), ' x0 =', f(X0), ' y0 = 1/2;  t_a =', f(ta), ' t_b =', f(tb))
if __name__ == '__main__':
    report()
