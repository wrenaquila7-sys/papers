# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""The functions (5) of the exit cosine c, their derivatives, and enclosures on mesh intervals.

S_m(t) = int_0^t sin^m v dv by S_0 = t, S_1 = 1 - c, S_m = (-c b^{m-1} + (m-1) S_{m-2})/m, t = arccos c, b = sin t.
h = b^{n-1}/((n-1) S_{n-2}),  H = b^n/(n S_{n-1}),  g = h - c,  ell = h - (n-1) c h/(n H),  L = H g/(h b^2),
ell2 = 1/n - (n-1) c g/(n b^2),  k1 = ell2 - L ell,  k2 = 1/n - H ell,  psi = om (n-1) h / b^{n-1},  om = omega_{n-1}/omega_{n-2}.
Derivatives in c (subscript c) by the product rule from h_c = (n-1) h g/b^2 and H_c = n H (H-c)/b^2; derivatives in h
(primes) are f_c/h_c; psi'' = psi b^2/((n-1) h g^3) and ell'' = ((H-c) g - k2 b^2)/((n-1) h H g^3) as in (7).
"""
from fractions import Fraction as F
import math
from iv import I, cv, frac, PI, acos_frac, hullall

def omega_ratio(n):
    """omega_{n-1}/omega_{n-2} = sqrt(pi) Gamma((n-1)/2)/Gamma(n/2) as an interval"""
    if n % 2 == 0:
        m = n // 2
        return PI * F(math.factorial(2 * m - 2), 4 ** (m - 1) * math.factorial(m - 1) ** 2)
    m = (n - 1) // 2
    return cv(F(math.factorial(m - 1) * 4 ** m * math.factorial(m), math.factorial(2 * m)))

class ExitFunctions:

    def __init__(self, n):
        self.n = n
        self.om = omega_ratio(n)
        self.n1 = F(n - 1, n)

    def derived(self, c, b2, h, H, g):
        n = self.n
        n1 = self.n1
        ell = h - c * h * n1 / H
        L = H * g / (h * b2)
        ell2 = F(1, n) - c * g * n1 / b2
        k1 = ell2 - L * ell
        k2 = F(1, n) - H * ell
        return dict(c=c, b2=b2, h=h, H=H, g=g, ell=ell, L=L, ell2=ell2, k1=k1, k2=k2)

    def derivs(self, v):
        """derivatives in c (suffix _c) and in h (suffix p), from the values in v (points or intervals)"""
        n, n1 = (self.n, self.n1)
        c, b2, h, H, g, ell, L = (v['c'], v['b2'], v['h'], v['H'], v['g'], v['ell'], v['L'])
        h_c = h * g * (n - 1) / b2
        H_c = H * (H - c) * n / b2
        g_c = h_c - 1
        ell_c = h_c - (h / H + c * h_c / H - c * h * H_c / (H * H)) * n1
        L_c = L * (H_c / H + g_c / g - h_c / h + c * 2 / b2)
        ell2_c = -(g / b2 + c * g_c / b2 + c * c * g * 2 / (b2 * b2)) * n1
        k1_c = ell2_c - L_c * ell - L * ell_c
        k2_c = -(H_c * ell) - H * ell_c
        d = dict(h_c=h_c, H_c=H_c, g_c=g_c, ell_c=ell_c, L_c=L_c, ell2_c=ell2_c, k1_c=k1_c, k2_c=k2_c)
        d.update(ellp=ell_c / h_c, Lp=L_c / h_c, k1p=k1_c / h_c, k2p=k2_c / h_c, Hp=H_c / h_c)
        if 'psi' in v:
            psi = v['psi']
            d['psi_c'] = psi * h * (n - 1) / b2
            d['psip'] = psi / g
            d['psi2'] = psi * b2 / (h * g * g * g * (n - 1))
        d['ell2p_formula'] = ((H - c) * g - v['k2'] * b2) / (h * H * g * g * g * (n - 1))
        return d

    def point(self, c):
        """all functions at an exact rational c in (-1, 1)"""
        n = self.n
        c = F(c)
        ci = cv(c)
        b2 = cv(1 - c * c)
        b = b2.sqrt()
        t = acos_frac(c)
        S = [t, cv(1 - c)]
        bp = [cv(1), b]
        for m in range(2, n + 1):
            bp.append(bp[-1] * b)
        for m in range(2, n):
            S.append((-(ci * bp[m - 1]) + S[m - 2] * (m - 1)) / m)
        h = bp[n - 1] / (S[n - 2] * (n - 1))
        H = bp[n] / (S[n - 1] * n)
        g = h - ci
        v = self.derived(ci, b2, h, H, g)
        v['psi'] = self.om * h * (n - 1) / bp[n - 1]
        v['b'] = b
        v.update(self.derivs(v))
        return v

    def box(self, pa, pb, pm, ca, cb):
        """enclosures on [ca, cb] from the point data pa, pb (ends) and pm (midpoint): h, H, psi by monotonicity,
        the others by the mean value theorem from the midpoint, iterated"""
        n = self.n
        c = I(cv(ca).lo, cv(cb).hi)
        b2 = 1 - c.sqr()
        h = pa['h'].hull(pb['h'])
        H = pa['H'].hull(pb['H'])
        psi = pa['psi'].hull(pb['psi'])
        dc = c - cv(F(ca + cb) / 2)
        g = I(h.lo - c.hi, h.hi - c.lo)
        v = self.derived(c, b2, h, H, g)
        v['psi'] = psi
        for it in range(3):
            d = self.derivs(v)
            new = dict(v)
            for f, fc in (('g', 'g_c'), ('ell', 'ell_c'), ('L', 'L_c'), ('ell2', 'ell2_c'), ('k1', 'k1_c'), ('k2', 'k2_c')):
                x = pm[f] + d[fc] * dc
                new[f] = x.meet(v[f]) if x.lo <= v[f].hi and v[f].lo <= x.hi else None
                if new[f] is None:
                    raise AssertionError('empty intersection in box for %s' % f)
            v = new
        v.update(self.derivs(v))
        return v
