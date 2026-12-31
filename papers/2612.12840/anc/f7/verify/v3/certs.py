import json, os
import numpy as np
from fractions import Fraction
from ia import IV, PI
from tables import Table
from slack import Spec
HERE = os.path.dirname(os.path.abspath(__file__))

def _inv(x):
    k = int(round(1.0 / x))
    assert abs(1.0 / k - x) < 1e-15, 'grid step must be 1/integer'
    return k

def bip_constants():
    s5 = IV(np.float64(5.0)).sqrt()
    lamP = 3.0 - s5
    lamE = (5.0 - s5) / 3.0
    c0 = (5.0 - s5 * 2.0).sqrt() - PI * (43.0 - s5 * 11.0) / 15.0
    return (lamE, lamP, c0)

def frac_iv(fr):
    f = float(fr)
    lo = f if Fraction(f) <= fr else float(np.nextafter(f, -np.inf))
    hi = f if Fraction(f) >= fr else float(np.nextafter(f, np.inf))
    assert Fraction(lo) <= fr <= Fraction(hi)
    return IV(np.float64(lo), np.float64(hi))

def load_spec(kind, arg):
    if kind == 'bip':
        d = json.load(open(arg))
        TE = Table(d['GE_numerators'], d['denominator'], _inv(d['dtheta']), _inv(d['ds']), 'odd')
        TP = Table(d['GP_numerators'], d['denominator'], _inv(d['dtheta']), _inv(d['ds']), 'odd')
        assert TE.monotone and TP.monotone and TE.odd_exact and TP.odd_exact
        lamE, lamP, c0 = bip_constants()
        meta = dict(RMAX_deg_num=747, RMAX_deg_den=10)
        assert abs(d['RMAX_deg'] - 74.7) < 1e-12
        nb = os.path.join(HERE, 'N_box.json')
        if os.path.exists(nb):
            n = json.load(open(nb))
            meta['N_box'] = (np.array(n['lo']), np.array(n['hi']))
        return (Spec([lamP, lamE, lamE], c0, [TE, TP, TP], [1, 1, 1], 'bip'), meta)
    if kind.startswith('graph:'):
        t = int(kind.split(':')[1])
        d = json.load(open(arg))
        tabs = {}
        for k, tb in d['tables'].items():
            T = Table(tb['numerators'], tb['denominator'], tb['inv_dtheta'], tb['inv_ds'], tb['kind'])
            assert T.monotone and (tb['kind'] != 'odd' or T.odd_exact)
            tabs[int(k)] = T
        tri = d['triangles'][t]
        lam = [frac_iv(Fraction(d['lam_num'][v], d['lam_den'])) for v in tri]
        c = frac_iv(Fraction(d['c_num'][t], d['c_den']))
        terms = d['terms'][t]
        T3 = [tabs[terms[k]['table']] for k in range(3)]
        sg = [terms[k]['sign'] if terms[k]['kind'] == 'gen' else 1 for k in range(3)]
        num, den = (Fraction(d['RMAX_deg']).limit_denominator(1000).numerator, Fraction(d['RMAX_deg']).limit_denominator(1000).denominator)
        assert Fraction(num, den) == Fraction(747, 10)
        return (Spec(lam, c, T3, sg, 'graph%s:t%d' % (d.get('name', ''), t)), dict(RMAX_deg_num=747, RMAX_deg_den=10))
    raise ValueError(kind)
