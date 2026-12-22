import numpy as np
from ia import IV, J, PI, HALF_PI, gsin, gcos, gatan, gsqrt, gsqr
REG1_HI, REG3_LO, REG2_LO, REG2_HI = (1.2, 1.95, 0.35, 2.8)

def _sel(m, a, b):
    if isinstance(a, J):
        return J.where(m, a, b)
    return IV.where(m, a, b)

def phi(h, cR):
    hv = h.v if isinstance(h, J) else h
    v, u = (gsin(h), gcos(h))
    with np.errstate(all='ignore'):
        r1 = gatan(cR * v / u)
        r3 = r1 + PI
        r2 = HALF_PI - gatan(u / (cR * v))
    m1 = hv.hi < REG1_HI
    m3 = ~m1 & (hv.lo > REG3_LO)
    m2 = ~m1 & ~m3 & (hv.lo > REG2_LO) & (hv.hi < REG2_HI)
    ok = m1 | m2 | m3
    out = _sel(m1, r1, _sel(m3, r3, r2))
    return (out, ok, v, u)

class Spec:

    def __init__(self, lam, c, tables, signs, name=''):
        self.lam, self.c, self.tables, self.signs, self.name = (lam, c, tables, signs, name)

def evaluate(spec, R, X, Y, want_parts=False):
    hA = X * PI
    oneX = 1.0 - X
    hB = oneX * Y * PI
    hC = oneX * (1.0 - Y) * PI
    sR, cR = (gsin(R), gcos(R))
    sR2 = gsqr(sR)
    tau_sum = None
    th = []
    ss = []
    ph = []
    okall = None
    for h in (hA, hB, hC):
        p, ok, v, u = phi(h, cR)
        sig = sR * v
        ce2 = 1.0 - gsqr(sig)
        ce = gsqrt(ce2)
        t = sig / ce
        th.append(gatan(t) * 2.0)
        ss.append(sR / cR * (u / ce))
        term = u * v / ce2
        tau_sum = term if tau_sum is None else tau_sum + term
        ph.append(p)
        okall = ok if okall is None else okall & ok
    tau = sR2 / cR * tau_sum / 3.0
    L = tau - spec.c
    for k in range(3):
        alpha = PI - ph[(k + 1) % 3] - ph[(k + 2) % 3]
        L = L - alpha * spec.lam[k]
        L = L - spec.tables[k].F(th[k], ss[k], spec.signs[k])
    if want_parts:
        return (L, okall, dict(theta=th, s=ss, phi=ph, tau=tau))
    return (L, okall)

def box_vars(lo, hi, order=1):
    return [J.var(IV(lo[:, k], hi[:, k]), k, 3, order) for k in range(3)]
