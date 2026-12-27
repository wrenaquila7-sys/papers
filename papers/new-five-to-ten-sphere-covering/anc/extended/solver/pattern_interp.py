"""Exact projection data for larger n by polynomial interpolation.

With sigma = n(n-1)(n-2), T_k[p][q](n) = 36 sigma^2 |a0|^2 G_k[p][q] is the integer
    sum_{f2,f3,g2,g3} M_p[f2,f3] (sigma P2)[f2,g2] M_q[g2,g3] (sigma P3)[g3,f3],   M_p[f2,f3] = sum_{e1} a0[e1] 1{pattern(e1,f2,f3) = p}.
Summing over the coincidence patterns of the indices gives a polynomial in n for n >= 4: every new index contributes a falling factorial.
Degree: at most 8 free indices for f2, f3, g2, g3, 2 for each of sigma P2, sigma P3 off the diagonal (3 on the diagonal, where two free
indices are lost), and one free index in each of the two copies of a0 when a0 is the vector of L (|a0|^2 = 2(n-2)), none for the vector of
E (|a0|^2 = 4).  So the degree is at most 14 and 15 values determine T_k; the values at n = 6..20 are interpolated and the direct values at
n = 21..24 are checked.  quad is computed directly from its closed form."""
from fractions import Fraction as F
import json
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pattern import load_or_make, Patterns
BASE = list(range(6, 21))
CHECK = [21, 22, 23, 24]


def scale(n, k):
    s = n * (n - 1) * (n - 2)
    return 36 * s * s * (4 if k < 3 else 2 * (n - 2))


def lagrange(xs, ys, x):
    t = F(0)
    for i, xi in enumerate(xs):
        c = F(ys[i])
        for j, xj in enumerate(xs):
            if j != i:
                c = c * (x - xj) / (xi - xj)
        t += c
    return t


def make(ns, folder, log=print):
    data = {n: load_or_make(n, folder) for n in BASE + CHECK}
    pats = data[6]['pats6']
    assert all(d['pats6'] == pats and d['cub'] == d['cub_alt'] for d in data.values()) and len(pats) == 7
    T = {}
    for k in range(4):
        for p in range(7):
            for q in range(7):
                ys = [data[n]['cub'][k][p][q] * scale(n, k) for n in BASE]
                assert all(y.denominator == 1 for y in ys)
                T[k, p, q] = ys
                for n in CHECK:
                    assert lagrange(BASE, ys, n) == data[n]['cub'][k][p][q] * scale(n, k), (n, k, p, q)
    log('interpolation of degree 14 reproduces the direct values at n = 21..24 exactly (196 entries each)')
    enc = lambda m: {json.dumps(list(a)): str(v) for a, v in m.items()}
    for n in ns:
        path = os.path.join(folder, 'patterns_n%d.json' % n)
        if os.path.exists(path):
            log('n = %d: file exists, kept' % n)
            continue
        cub = [[[str(lagrange(BASE, T[k, p, q], n) / scale(n, k)) for q in range(7)] for p in range(7)] for k in range(4)]
        pt = Patterns.__new__(Patterns)
        pt.n, pt.N, pt.sig = n, n * (n - 1) // 2, n * (n - 1) * (n - 2)
        quad = {A: enc(pt.quad(A)) for A in 'EL'}
        json.dump(dict(quad=quad, quart={'E': {}, 'L': {}}, pats6=[list(p) for p in pats], cub=cub, cub_alt=cub, source='interpolated'), open(path, 'w'))
        log('n = %d: written' % n)


if __name__ == '__main__':
    make([int(a) for a in sys.argv[1:]], os.path.join(HERE, '..', 'pat'))
