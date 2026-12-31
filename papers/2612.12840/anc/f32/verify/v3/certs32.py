import json, os
import numpy as np
from fractions import Fraction
from ia import IV, PI, _dn, _up
from slack import Spec
from tables32 import NUTable
from consts32 import LAM5, LAM6, MSTAR
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, '..', '..', 'cert32_C.json')
CORNERS = {0: 'HHH', 1: 'LHH', 2: 'HLL', 3: 'LLL'}

def scalar(v):
    return IV(np.float64(v.lo[0]), np.float64(v.hi[0]))

def load_all(path=CERT):
    d = json.load(open(path))
    TH, SK = (d['theta_knots'], d['s_knots'])
    tabs = {cl: NUTable(TH, SK, d['nodes'][cl], d['node_scale']) for cl in ('LL', 'HL', 'HH')}
    kf = float(d['kappa'])
    kd = Fraction(d['kappa'])
    KAP = IV(np.float64(_dn(kf)), np.float64(_up(kf)))
    assert Fraction(float(KAP.lo)) <= kd <= Fraction(float(KAP.hi))
    lam = {'L': scalar(LAM5), 'H': scalar(LAM6)}
    ref = {'L': PI * 2.0 / 5.0, 'H': PI / 3.0}
    ms = scalar(MSTAR)
    specs = {}
    for k in range(4):
        cs = CORNERS[k]
        if k == 1:
            c = ms
        else:
            q = IV(np.float64(_dn((k - 1) / 5.0)), np.float64(_up((k - 1) / 5.0)))
            assert Fraction(float(q.lo)) <= Fraction(k - 1, 5) <= Fraction(float(q.hi))
            c = ms + KAP * q
        for i in range(3):
            c = c - lam[cs[i]] * ref[cs[i]]
        side_cl = [''.join(sorted(cs[(i + 1) % 3] + cs[(i + 2) % 3])) for i in range(3)]
        specs[k] = Spec([lam[cs[i]] for i in range(3)], c, [tabs[side_cl[i]] for i in range(3)], [1, 1, 1], 'f32_k%d' % k)
    meta = dict(RMAX_deg=float(d['rmax_deg']), kappa_str=d['kappa'], KAPPA=KAP, tables=tabs)
    return (specs, meta)
