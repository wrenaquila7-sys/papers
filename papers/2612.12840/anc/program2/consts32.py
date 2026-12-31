"""consts32.py -- rigorous enclosures of the thirty-two-face constants, computed from their definitions:
  T0 = spherical triangle with angles (2 pi/5, pi/3, pi/3) at corners (0 = class L, 1, 2 = class H);
  mstar = tau(T0); lam5 = d tau / d A, lam6 = d tau / d B (= d tau / d C) at T0, tau viewed as a function of the three angles.
Route: angles -> circle coordinates (S = (A+B+C)/2, cot^2 R = cos(S-A)cos(S-B)cos(S-C)/(-cos S), beta_k = S - alpha_k,
cot h_k = cos R tan beta_k) -> tau = (1/3) tan R sin R sum sin h cos h / (1 - sin^2 R sin^2 h), with first-order AD over arb at a point.
Run as a script: compares with the closed forms (e:lam) of the paper, with the 40-digit decimals stored in cert32_C.json, with the
minimal polynomial 6561 x^8 - 351378 x^6 + 4728699 x^4 - 3765402 x^2 + 22201 of tau0, and with mpmath finite differences; checks the
window pi lam6/3 < kappa < pi lam5/3.
"""
from flint import arb, ctx
import ivcore as C


def tau_of_angles(A, B, Cc):
    S = (A + B + Cc) / 2
    def cosx(x):
        return C.cos(x)
    cot2 = cosx(S - A) * cosx(S - B) * cosx(S - Cc) / (-cosx(S))
    R = C.atan(1 / C.sqrt(cot2))
    sR, cR = C.sin_cos(R)
    tR = sR / cR
    tot = None
    for al in (A, B, Cc):
        beta = S - al
        sb, cb = C.sin_cos(beta)
        h = C.atan(1 / (cR * sb / cb))
        sh, ch = C.sin_cos(h)
        term = sh * ch / (1 - sR * sR * sh * sh)
        tot = term if tot is None else tot + term
    return tR * sR * tot / 3


def constants(prec=256):
    old = ctx.prec
    ctx.prec = prec
    P = C.pi()
    A = C.AD(2 * P / 5, [C.ONE, C.ZERO, C.ZERO])
    B = C.AD(P / 3, [C.ZERO, C.ONE, C.ZERO])
    Cc = C.AD(P / 3, [C.ZERO, C.ZERO, C.ONE])
    t = tau_of_angles(A, B, Cc)
    res = {'mstar': t.v, 'lam5': t.g[0], 'lam6': t.g[1], 'lam6_C': t.g[2]}
    ctx.prec = old
    return res


def closed_forms(prec=256):
    old = ctx.prec
    ctx.prec = prec
    s5 = arb(5).sqrt(); s3 = arb(3).sqrt()
    d = 1 / s5
    b0 = ((1 + 2 * d) / 3).sqrt()
    x = (3 - s5) / 2
    y = ((1 - b0) / (1 + b0)).sqrt()
    sa = (2 * y - x) / s3
    sb = (2 * x - y) / s3
    V32 = 20 * (x * sa + 2 * y * sb)
    U = 2 * (2 * C.pi() / 5).sin() * (1 + x * x) * sa
    W = s3 * (1 + y * y) * sb
    J = (x * x + sa * sa) / 6
    lam5 = J + (U + 2 * b0 * W) / 3
    lam6 = J + (b0 * U + (1 + s5 / 3) * W) / 3
    ctx.prec = old
    return {'V32': V32, 'mstar': V32 / 60, 'lam5': lam5, 'lam6': lam6}


if __name__ == '__main__':
    import json
    from fractions import Fraction
    r = constants()
    a = closed_forms()
    out = {}
    for k in ('mstar', 'lam5', 'lam6'):
        out[k] = {'from_definition': r[k].str(45), 'closed_form': a[k].str(45), 'overlap': bool(r[k].overlaps(a[k]))}
    out['lam6_B_vs_C'] = bool(r['lam6'].overlaps(r['lam6_C']))
    ctx.prec = 256
    import load_certs32
    dec = json.load(open(load_certs32.PATH))
    for k in ('lam5', 'lam6', 'mstar'):
        dv = arb(dec[k])
        out[k]['json_decimal_minus_exact'] = (dv - r[k]).str(5)
    m = r['mstar']
    poly = 6561 * m ** 8 - 351378 * m ** 6 + 4728699 * m ** 4 - 3765402 * m ** 2 + 22201
    out['minpoly_at_mstar'] = poly.str(5)
    out['V32'] = (60 * r['mstar']).str(30)
    kap = Fraction(dec['kappa'])
    kapa = arb(kap.numerator) / arb(kap.denominator)
    lo = C.pi() * r['lam6'] / 3; hi = C.pi() * r['lam5'] / 3
    out['kappa'] = dec['kappa']
    out['window'] = [lo.str(20), hi.str(20)]
    out['kappa_in_window'] = bool(lo < kapa < hi)
    out['coef_X'] = ((2 * C.pi() * r['lam5'] - 6 * kapa) / 5).str(12)
    out['coef_Y'] = (kapa - C.pi() * r['lam6'] / 3).str(12)
    # float finite-difference cross-check of lam5, lam6 with mpmath (independent of the AD)
    import mpmath as mp
    mp.mp.dps = 40
    def tau_f(A, B, Cc):
        S = (A + B + Cc) / 2
        cot2 = mp.cos(S - A) * mp.cos(S - B) * mp.cos(S - Cc) / (-mp.cos(S))
        R = mp.atan(1 / mp.sqrt(cot2))
        tot = 0
        for al in (A, B, Cc):
            h = mp.atan(1 / (mp.cos(R) * mp.tan(S - al)))
            tot += mp.sin(h) * mp.cos(h) / (1 - mp.sin(R) ** 2 * mp.sin(h) ** 2)
        return mp.tan(R) * mp.sin(R) * tot / 3
    hh = mp.mpf('1e-15')
    A0, B0 = 2 * mp.pi / 5, mp.pi / 3
    out['fd_lam5'] = mp.nstr((tau_f(A0 + hh, B0, B0) - tau_f(A0 - hh, B0, B0)) / (2 * hh), 25)
    out['fd_lam6'] = mp.nstr((tau_f(A0, B0 + hh, B0) - tau_f(A0, B0 - hh, B0)) / (2 * hh), 25)
    print(json.dumps(out, indent=1))
