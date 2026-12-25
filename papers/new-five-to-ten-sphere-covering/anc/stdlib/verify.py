# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""Second verification, with the Python standard library only, of the finite checks (Lemma 13) of the paper
"The simplex bound for coverings of spheres of dimensions five to ten".

Run:  python3 -I -S verify.py [n ...]      (all n = 6, ..., 11 by default; -S keeps site-packages out)
Prints a log and writes runs/verify_n<n>.json and patterns_n<n>.json (exact projection data) next to this file.
README.txt in the parent folder says what is checked and how."""
import sys
import os
import json
import time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from iv import I, cv, frac, PI, acos_frac
from orth import Family
from conc import Mesh, Regular, concentration
from final import Expansion, final_inequality
S_LO = F(2, 5)
CONFIG = {6: (F(17, 20), 1000, F(1, 40), 2000, F(1, 200)), 7: (F(87, 100), 1000, F(1, 40), 2000, F(1, 400)), 8: (F(89, 100), 1000, F(1, 40), 2000, F(1, 800)), 9: (F(9, 10), 2000, F(1, 40), 2000, F(1, 800)), 10: (F(91, 100), 4000, F(1, 50), 4000, F(1, 1600)), 11: (F(92, 100), 4000, F(1, 50), 4000, F(1, 1600))}

def run(n, K=8, case2=None, log=print):
    t0 = time.time()
    s_n, M, bandw, ncell, width = CONFIG[n]
    if case2 is None:
        case2 = n == 11
    res = dict(n=n, s_n=str(s_n))
    log('n = %d (sphere S^%d), s_n = %s' % (n, n - 1, s_n))
    fam = Family(n, F(-1, n) - F(1, 1000), F(975, 1000))
    reg = Regular(n, fam)
    log(' Part 1')
    p_cross = reg.psi(1 - F(1, n))
    p_simp = reg.psi(1 - F(1, n * n))
    assert (p_cross - 2 * n).mag().fhi() < 1e-30 and (p_simp - (n + 1)).mag().fhi() < 1e-30
    log('   controls: Psi_*(1-1/n) - 2n in %r, Psi_*(1-1/n^2) - (n+1) in %r' % (p_cross - 2 * n, p_simp - (n + 1)))
    gaps = []
    for k in range(2, n):
        g = n + k - reg.psi(1 - F(k, n * n))
        assert g.gt0(), ('count bound fails', n, k)
        gaps.append(g.flo())
    res['count_gap_min'] = min(gaps)
    res['count_gaps'] = gaps

    def cos_theta(s):
        a = 1 - F(n, n - 1) * s
        return a / (1 + (n - 2) * a)
    ct_hi, ct_lo = (cos_theta(F(5, 12)), cos_theta(s_n))
    assert ct_hi < F(3, 10) and ct_lo > F(-1, 2)
    assert ((cv(5).sqrt() - 1) / 4).lo > cv(F(3, 10)).hi
    assert s_n > 1 - F(1, n)
    res['cos_theta_range'] = [float(ct_lo), float(ct_hi)]
    res['psi_half'] = reg.psi(F(1, 2)).mid_float()
    log('   Psi_*(1/2) = %.6f; smallest n+k-Psi_*(1-k/n^2), 1<k<n: %.4f; cos(theta) in [%.4f, %.4f] on [5/12, s_n]; s_n - (1-1/n) = %.4f' % (res['psi_half'], min(gaps), float(ct_lo), float(ct_hi), float(s_n - 1 + F(1, n))))
    log(' Part 2')
    mesh = Mesh(n, M, 1 - 2 * s_n, log=log)
    bands, weta = concentration(n, mesh, reg, S_LO, s_n, bandw, ncell, log=log)
    res['R0_max'] = max((b['Rint'][0].fhi() for b in bands))
    res['disp_max'] = max((b['disp'].fhi() for b in bands))
    res['eta_max'] = weta
    res['bands'] = [dict(s0=str(b['s0']), s1=str(b['s1']), R=[x.fhi() for x in b['Rint']], disp=b['disp'].fhi(), refs=[str(F(j, M)) for j in b['refs']]) for b in bands]
    assert bands[0]['s0'] == S_LO and bands[-1]['s1'] == s_n
    for b0, b1 in zip(bands, bands[1:]):
        assert b0['s1'] == b1['s0']
    log(' Part 3')
    X = Expansion(n, fam, HERE, K=K, log=log)
    worst, store = final_inequality(n, X, bands, width, use_case2=case2, log=log)
    res['margin_min'] = worst[0]
    res['margin_at'] = [worst[1], worst[2], worst[3]]
    res['cells'] = len(store)
    res['seconds'] = time.time() - t0
    log(' PASS n = %d: largest R(0) %.4f, largest s - s_M %.4f, smallest count gap %.4f, smallest margin %.4f (%.0f s)' % (n, res['R0_max'], res['disp_max'], res['count_gap_min'], res['margin_min'], res['seconds']))
    os.makedirs(os.path.join(HERE, 'runs'), exist_ok=True)
    tag = '' if case2 == (n == 11) else '_case2' if case2 else '_nocase2'
    json.dump(res, open(os.path.join(HERE, 'runs', 'verify_n%d%s.json' % (n, tag)), 'w'), indent=1)
    return res
if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    K = 8
    for a in sys.argv[1:]:
        if a.startswith('--K='):
            K = int(a[4:])
    dims = [int(x) for x in args] or sorted(CONFIG)
    case2 = False if '--nocase2' in sys.argv else None
    rows = []
    for n in dims:
        rows.append(run(n, K=K, case2=case2))
        sys.stdout.flush()
    print('\n n   s_n     R(0)    s - s_M   count gap   margin')
    for r in rows:
        print('%2d   %-6s  %.4f   %.4f    %.4f      %.4f' % (r['n'], r['s_n'], r['R0_max'], r['disp_max'], r['count_gap_min'], r['margin_min']))
    print('ALL CHECKS PASSED for n in', dims)
