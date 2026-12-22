"""load_certs.py -- the seven-face inequalities, built from the certificate files:
  bipyramid from ../f7/bip_cert.json (lam = (3 - sqrt5, (5 - sqrt5)/3, (5 - sqrt5)/3), corner 0 = apex, tables (GE, GP, GP));
  the other four triangulations from ../f7/verify/exact_g{1..4}.json (corner k of triangle t is vertex triangles[t][k],
  lam_k = lam_num[vertex]/lam_den, c = c_num[t]/c_den, terms[t][k] = table and sign for side k).
Every number is exact (Fraction) until it is turned into an arb ball.  Knots are exact rationals i/inv_dtheta, j/inv_ds.
"""
import json, os
from fractions import Fraction
from flint import arb
import ivcore as C

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def sqrt5():
    return arb(5).sqrt()


def bip_constants():
    s5 = sqrt5()
    lamE = (5 - s5) / 3
    lamP = 3 - s5
    c0 = (5 - 2 * s5).sqrt() - C.pi() * (43 - 11 * s5) / 15
    return lamE, lamP, c0


def load_bip(path=None):
    path = path or os.path.join(BASE, 'f7/bip_cert.json')
    d = json.load(open(path))
    den = d['denominator']
    assert den == 2 ** 20
    assert d['dtheta'] == 0.1 and d['ds'] == 0.1
    NT, NS = d['NT'], d['NS']
    tk = [Fraction(i, 10) for i in range(NT)]
    sk = [Fraction(j, 10) for j in range(NS)]
    tabs = {}
    for nm in ('GE', 'GP'):
        N = d[nm + '_numerators']
        assert len(N) == NT and all(len(r) == NS for r in N)
        assert all(isinstance(x, int) for r in N for x in r)
        V = [[Fraction(x, den) for x in r] for r in N]
        tabs[nm] = C.odd_table(tk, sk, V, nm)
        # exact admissibility: column 0 zero, nondecreasing in j on the integers
        assert all(r[0] == 0 for r in N), nm
        assert all(r[j] <= r[j + 1] for r in N for j in range(NS - 1)), nm
    lamE, lamP, c0 = bip_constants()
    ineq = C.Inequality([lamP, lamE, lamE], c0,
                        [C.Term(tabs['GE'], 1), C.Term(tabs['GP'], 1), C.Term(tabs['GP'], 1)], name='bip')
    return ineq, d, tabs


def load_graph(g, path=None):
    path = path or os.path.join(BASE, 'f7/verify/exact_g%d.json' % g)
    d = json.load(open(path))
    tabs = {}
    for key, t in d['tables'].items():
        den = t['denominator']
        N = t['numerators']
        NT = t['NT']
        assert len(N) == NT
        tk = [Fraction(i, t['inv_dtheta']) for i in range(NT)]
        if t['kind'] == 'gen':
            nc = t['ncols']
            assert nc % 2 == 1 and all(len(r) == nc for r in N)
            sk = [Fraction(j - (nc - 1) // 2, t['inv_ds']) for j in range(nc)]
            V = [[Fraction(x, den) for x in r] for r in N]
            T = C.Table(tk, sk, V, 'g%d_t%s' % (g, key))
            assert all(r[j] <= r[j + 1] for r in N for j in range(nc - 1)), ('monotone', key)
        elif t['kind'] == 'odd':
            nc = t['ncols']
            assert all(len(r) == nc for r in N)
            assert all(r[0] == 0 for r in N)
            assert all(r[j] <= r[j + 1] for r in N for j in range(nc - 1)), ('monotone', key)
            sk = [Fraction(j, t['inv_ds']) for j in range(nc)]
            V = [[Fraction(x, den) for x in r] for r in N]
            T = C.odd_table(tk, sk, V, 'g%d_t%s' % (g, key))
        else:
            raise ValueError(t['kind'])
        tabs[int(key)] = (t['kind'], T)
    lam = [C.frac_to_arb(Fraction(n, d['lam_den'])) for n in d['lam_num']]
    ineqs = []
    for ti, tri in enumerate(d['triangles']):
        terms = []
        for k in range(3):
            tm = d['terms'][ti][k]
            kind, T = tabs[tm['table']]
            assert kind == tm['kind']
            sg = tm['sign']
            if kind == 'odd':
                assert sg == 1
            terms.append(C.Term(T, sg))
        c = C.frac_to_arb(Fraction(d['c_num'][ti], d['c_den']))
        ineqs.append(C.Inequality([lam[v] for v in tri], c, terms, name='g%d_t%d' % (g, ti)))
    return ineqs, d, tabs
