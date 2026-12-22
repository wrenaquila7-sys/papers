"""load_certs32.py -- the four thirty-two-face inequalities from ../f32/cert32_C.json, with EXACT constants:
   lam5, lam6, mstar = the exact first-order data at T0 (consts32.constants), kappa = the decimal in the file read as an exact rational.
   Knots: the decimal strings of the file read as exact rationals (default), or as their binary64 values if the environment variable
   F32_READING=binary64 is set (then kappa is also replaced by its binary64 value).  Tables: odd extension of nodes / 2^30 on (theta, |s|).
   slack_k = tau - sum_i lam_{c_i} alpha_i - sum_i G_{class(side i)}(theta_i, s_i) - c_k,
   c_k = mstar + kappa (k-1)/5 - sum_i lam_{c_i} ref_{c_i},   ref_L = 2 pi/5, ref_H = pi/3.
   Corner orders: k=0 (H,H,H), k=1 (L,H,H), k=2 (H,L,L), k=3 (L,L,L); side i is opposite corner i and its class is the sorted
   pair of its endpoint classes ('HL' in the file is the mixed class LH).
RMAX tags: 'R0' = arccos(5/6), '451' = 45.1 deg = 451 pi/1800.
"""
import json, os
from fractions import Fraction
from flint import arb, ctx
import ivcore as C
import consts32

PATH = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'f32', 'cert32_C.json')
_CACHE = {}


READING = os.environ.get('F32_READING', 'decimal')   # 'decimal' (default: knots and kappa as exact decimals) or 'binary64'


def _num(x):
    return Fraction(x) if READING == 'decimal' else Fraction(float(x))


def tables(path=PATH):
    d = json.load(open(path))
    scale = d['node_scale']
    assert scale == 2 ** 30
    tk = [_num(x) for x in d['theta_knots']]
    sk = [_num(x) for x in d['s_knots']]
    assert sk[0] == 0
    T = {}
    for cl in ('LL', 'HL', 'HH'):
        N = d['nodes'][cl]
        assert len(N) == len(tk) and all(len(r) == len(sk) for r in N)
        assert all(isinstance(x, int) for r in N for x in r)
        assert all(r[0] == 0 for r in N), cl
        assert all(r[j] <= r[j + 1] for r in N for j in range(len(sk) - 1)), cl
        V = [[Fraction(x, scale) for x in r] for r in N]
        T[cl] = C.odd_table(tk, sk, V, cl)
    return T, d


CORNERS = {0: 'HHH', 1: 'LHH', 2: 'HLL', 3: 'LLL'}


def side_class(cls, i):
    a, b = cls[(i + 1) % 3], cls[(i + 2) % 3]
    return ''.join(sorted([a, b]))   # 'HH', 'HL', 'LL'


def load_type(k, tag='R0', path=PATH):
    key = (k, tag, ctx.prec)
    if key in _CACHE:
        return _CACHE[key]
    T, d = tables(path)
    cst = consts32.constants(prec=max(ctx.prec, 128))
    lam5 = cst['lam5']; lam6 = cst['lam6']; mstar = cst['mstar']
    kap = _num(d['kappa'])
    kappa = arb(kap.numerator) / arb(kap.denominator)
    P = C.pi()
    lamc = {'L': lam5, 'H': lam6}
    refc = {'L': 2 * P / 5, 'H': P / 3}
    cls = CORNERS[k]
    lam = [lamc[c] for c in cls]
    c = mstar + kappa * (k - 1) / 5
    for ch in cls:
        c = c - lamc[ch] * refc[ch]
    terms = [C.Term(T[side_class(cls, i)], 1) for i in range(3)]
    ineq = C.Inequality(lam, c, terms, name='f32_k%d' % k)
    if tag == 'R0':
        rmax = (arb(5) / 6).acos()
    elif tag == '451':
        rmax = arb(451) * P / 1800
    else:
        raise ValueError(tag)
    _CACHE[key] = (ineq, rmax)
    return ineq, rmax
