# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""Gaussian measures of regular cones, rigorously, from Schlafli's formula as an ODE in the inner product a.

Q0(k, a): Gaussian measure of the nonnegative cone of k unit generators with common inner product a.
N(k, a):  sum of the Gaussian measures of its k projected facets (each a regular cone with k-1 generators).
For the dihedral angle theta_k(a) = arccos(a/(1+(k-2)a)) one has (Schlafli in Gaussian form)
    dQ0(k)/dtheta_k = k(k-1)/(4 pi) Q0(k-2),     dN(k)/dtheta_k = k(k-1)/(4 pi) N(k-2),
    theta_k'(a) = -1/((1+(k-2)a) sqrt((1+(k-1)a)(1+(k-3)a))),
with Q0(0) = 1, N(0) = 0, Q0(1) = 1/2, N(1) = 1, and Q0(k, 0) = 2^-k, N(k, 0) = k 2^(1-k) (orthants).
We build Taylor series in a around a chain of centres c, starting at c = 0.  On the complex disc |a - c| <= R, which
avoids the zeros of 1+(k-1)a, 1+(k-2)a, 1+(k-3)a (and of 1-a for k = 2), |theta_k'| <= T_k, and by the integral
equation |Q0(k)| <= |Q0(k, c)| + k(k-1)/(4 pi) R T_k sup|Q0(k-2)|.  Cauchy's estimate then bounds the scaled Taylor
coefficients, which bounds the tail of the series at |a - c| = rho R, rho < 1, by Y rho^(J+1)/(1-rho).
"""
from fractions import Fraction as F
from iv import I, cv, frac, PI, ONE, P
import iv

def _series_theta(k, c, R, J):
    """scaled Taylor coefficients (in u, a = c + R u) of theta_k'(a), and an upper bound T on |theta_k'| for |u| <= 1"""
    A0, B0, C0 = (1 + (k - 2) * c, 1 + (k - 1) * c, 1 + (k - 3) * c)
    al, be, ga = (F(k - 2) * R / A0, F(k - 1) * R / B0, F(k - 3) * R / C0)
    assert A0 > 0 and B0 > 0 and (C0 > 0) and (abs(al) < 1) and (abs(be) < 1) and (abs(ga) < 1), (k, c, R)
    g1, g2, g3 = ([], [], [])
    p1, p2, p3 = (cv(F(1)), cv(F(1)), cv(F(1)))
    b = F(1)
    mal, ibe, iga = (cv(-al), cv(be), cv(ga))
    for j in range(J + 1):
        g1.append(p1)
        g2.append(p2 * b)
        g3.append(p3 * b)
        p1, p2, p3 = (p1 * mal, p2 * ibe, p3 * iga)
        b = b * (F(-1, 2) - j) / (j + 1)
    s = conv(conv(g1, g2, J), g3, J)
    pref = -(1 / (cv(A0) * cv(B0 * C0).sqrt()))
    s = [pref * x for x in s]
    den = cv(A0 * (1 - abs(al))) * cv(B0 * (1 - abs(be)) * C0 * (1 - abs(ga))).sqrt()
    T = (1 / den).upper()
    return (s, T)

def conv(a, b, J):
    out = []
    for j in range(J + 1):
        acc = I(0, 0)
        for i in range(j + 1):
            acc = acc + a[i] * b[j - i]
        out.append(acc)
    return out

class Centre:

    def __init__(self, c, R, kmax, J, y0, z0):
        """y0[k], z0[k]: enclosures of Q0(k, c), N(k, c) for k = 0..kmax"""
        self.c, self.R, self.kmax, self.J = (c, R, kmax, J)
        zero = I(0, 0)
        ys = {0: [cv(1)] + [zero] * J, 1: [frac(1, 2)] + [zero] * J}
        zs = {0: [zero] * (J + 1), 1: [cv(1)] + [zero] * J}
        Y = {0: cv(1), 1: frac(1, 2)}
        Z = {0: zero, 1: cv(1)}
        for k in range(2, kmax + 1):
            th, T = _series_theta(k, c, R, J)
            kap = cv(F(k * (k - 1), 4)) / PI * R
            yk, zk = ([y0[k]], [z0[k]])
            ya, za = (ys[k - 2], zs[k - 2])
            for j in range(J):
                acc_y, acc_z = (I(0, 0), I(0, 0))
                for i in range(j + 1):
                    t = th[j - i]
                    acc_y = acc_y + ya[i] * t
                    acc_z = acc_z + za[i] * t
                yk.append(acc_y * kap / (j + 1))
                zk.append(acc_z * kap / (j + 1))
            ys[k], zs[k] = (yk, zk)
            Y[k] = (y0[k].mag() + kap * T * Y[k - 2]).upper()
            Z[k] = (z0[k].mag() + kap * T * Z[k - 2]).upper()
        self.ys, self.zs, self.Y, self.Z = (ys, zs, Y, Z)

    def evaluate(self, a):
        """enclosures of (Q0(k, a), N(k, a)) for k = 0..kmax at a Fraction a with |a - c| < R"""
        u = (F(a) - self.c) / self.R
        rho = abs(u)
        assert rho < 1
        ui = cv(u)
        tailf = cv(rho) ** (self.J + 1) / cv(1 - rho)
        out = {}
        for k in range(self.kmax + 1):
            res = []
            for coeffs, B in ((self.ys[k], self.Y[k]), (self.zs[k], self.Z[k])):
                acc = I(0, 0)
                for x in reversed(coeffs):
                    acc = acc * ui + x
                e = (B * tailf).hi
                res.append(I(acc.lo - e, acc.hi + e))
            out[k] = tuple(res)
        return (out, float(rho))

class Family:
    """chain of centres covering [a_bot, a_top] for k <= kmax"""

    def __init__(self, kmax, a_bot, a_top, J=140, log=None):
        self.kmax, self.J = (kmax, J)
        sneg = F(-1, kmax - 1)
        self.sneg = sneg

        def radius(c):
            r = F(9, 10) * min(c - sneg, 1 - c)
            return F(int(r * 10 ** 6), 10 ** 6)
        c0 = F(0)
        y0 = {k: cv(F(1, 2 ** k)) for k in range(kmax + 1)}
        z0 = {k: cv(F(k, 2 ** (k - 1))) if k >= 1 else I(0, 0) for k in range(kmax + 1)}
        first = Centre(c0, radius(c0), kmax, J, y0, z0)
        self.centres = [first]
        for direction, target in ((1, a_top), (-1, a_bot)):
            cur = first
            while direction > 0 and cur.c + cur.R / 4 < target or (direction < 0 and cur.c - cur.R / 4 > target):
                step = cur.R / 2
                nc = cur.c + direction * step
                nc = F(round(nc * 10 ** 6), 10 ** 6)
                if abs(nc - cur.c) > cur.R / 2:
                    nc = cur.c + direction * F(int(step * 10 ** 6), 10 ** 6)
                vals, rho = cur.evaluate(nc)
                ny = {k: vals[k][0] for k in vals}
                nz = {k: vals[k][1] for k in vals}
                cur = Centre(nc, radius(nc), kmax, J, ny, nz)
                self.centres.append(cur)
                if log:
                    log('   centre %.6f  R %.6f  width(Q0_kmax) %.2e  Y_kmax %.3g' % (float(cur.c), float(cur.R), ny[kmax].width_float(), cur.Y[kmax].fhi()))
        self.cache = {}

    def QN(self, k, a):
        """(Q0(k, a), N(k, a)) for a Fraction a in the covered range"""
        a = F(a)
        key = a
        if key not in self.cache:
            best = min(self.centres, key=lambda C: abs(a - C.c) / C.R)
            vals, rho = best.evaluate(a)
            assert rho <= 0.6, ('point outside the family', float(a), rho)
            self.cache[key] = vals
        return self.cache[key][k]

    def QN_all(self, a):
        self.QN(0, a)
        return self.cache[F(a)]
