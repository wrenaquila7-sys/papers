"""Second implementation of the certificates for n = 12, ..., 21: Python standard library only.

Run:  /usr/bin/python3 -I -S verify_sn.py N S_LO S_HI [options]       (see the option list below)
The bands [s_-, s_+] cover [S_LO, S_HI].  Every inequality is checked between integer intervals rounded outward.  Floats are used only
to choose references c0, the pair (p, q) and to print."""
from fractions import Fraction as F
import math
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fast
fast.install()
from iv import I, cv
from orth2 import Fam2
from conc_paper import Regular
from conc2 import Mesh2, Concentration
import minor
import graph4
import part3
from part3 import Expansion, ChiGrid, quartic_K, quartic_types, lead_lb
OPT = dict(band='1/100', split=None, band2='1/200', cell='1/3200', nchi='80', M='4000', ref='4', ncell='8000', ref2='', ncell2='', K='8', group='16', group2='4', pairs='on', pairstep='1/16', pairmax='6',
           nu_full='0', J='220', stop='0', tests='1', json='')


def options(argv):
    o = dict(OPT)
    pos = []
    for a in argv:
        if a.startswith('--'):
            k, _, v = a[2:].partition('=')
            assert k in o, 'unknown option ' + k
            o[k] = v if v else '1'
        else:
            pos.append(a)
    return pos, o


def part1(n, reg, s_lo, s_hi, log):
    p_cross, p_simp = reg.psi(1 - F(1, n)), reg.psi(1 - F(1, n * n))
    assert (p_cross - 2 * n).mag().fhi() < 1e-30 and (p_simp - (n + 1)).mag().fhi() < 1e-30
    gaps = []
    for k in range(2, n):
        g = n + k - reg.psi(1 - F(k, n * n))
        assert g.gt0(), ('count bound fails', n, k)
        gaps.append(g.flo())

    def cos_theta(s):
        a = 1 - F(n, n - 1) * s
        return a / (1 + (n - 2) * a)
    ct_hi, ct_lo = cos_theta(max(s_lo, F(5, 12))), cos_theta(s_hi)
    assert ct_hi < F(3, 10) and ct_lo > F(-1, 2)
    assert ((cv(5).sqrt() - 1) / 4).lo > cv(F(3, 10)).hi
    log(' Part 1: Psi_*(1-1/n) = 2n and Psi_*(1-1/n^2) = n+1 to 1e-30; min_{1<k<n} (n+k-Psi_*(1-k/n^2)) = %.6f > 0; cos(theta) in [%.4f, %.4f] in (-1/2, 3/10); s_hi - (1-1/n) = %+.4f' % (min(gaps), float(ct_lo), float(ct_hi), float(s_hi - 1 + F(1, n))))
    return min(gaps)


def run(n, s_lo, s_hi, o, log=print):
    t0 = time.time()
    M, nchi, K = int(o['M']), int(o['nchi']), int(o['K'])
    width = F(o['cell'])
    split = F(o['split']) if o['split'] else s_hi
    bw1, bw2, g1, g2 = F(o['band']), F(o['band2']), int(o['group']), int(o['group2'])
    log('stdlib certificate: n = %d (S^%d), s in [%s, %s]; bands %s%s; s_M cells %s, chi 1/%d, mesh 1/%d, refs %s/%d, s cells 1/%s, jets of order %d, Taylor length %s; numerators per %d cells%s; device %s; nu %s' % (
        n, n - 1, s_lo, s_hi, bw1, ' (from %s: %s)' % (split, bw2) if split < s_hi else '', width, nchi, M, o['ref'] + (' then ' + o['ref2'] if o['ref2'] else ''), M, o['ncell'] + (' then 1/' + o['ncell2'] if o['ncell2'] else ''), K, o['J'], g1, ' (then %d)' % g2 if split < s_hi else '',
        o['pairs'], 'in [0, n s_+/(n-1)]' if o['nu_full'] == '1' else 'at mu'))
    if o['pairs'] == 'on':
        pairs = minor.make_pairs([j * F(o['pairstep']) for j in range(int(F(o['pairmax']) / F(o['pairstep'])) + 1)])
    else:
        pairs = [(F(1, 2), F(1, 6))]
        minor.check_pair(*pairs[0])
    log(' minorants: %d pairs (p, q) proved for all real x' % len(pairs))
    if o['tests'] == '1':
        fast.self_test(log)
        minor.self_test(log)
        graph4.self_test(log)
    fam = Fam2(n, F(-1, n) - F(1, 1000), F(975, 1000), J=int(o['J']))
    reg = Regular(n, fam)
    gap = part1(n, reg, s_lo, s_hi, log)
    mesh = Mesh2(n, M, 1 - 2 * s_hi, log=lambda *a: None)
    conc1 = Concentration(n, mesh, reg, int(o['ref']), int(o['ncell']), nchi, nu_full=o['nu_full'] == '1')
    conc2 = Concentration(n, mesh, reg, int(o['ref2'] or o['ref']), int(o['ncell2'] or o['ncell']), nchi, nu_full=o['nu_full'] == '1')
    X = Expansion(n, fam, os.path.join(HERE, '..', 'pat'), K, pairs, log=log)
    grid = ChiGrid(n, nchi)
    log(' setup %.0f s' % (time.time() - t0))
    cells = {}
    s = s_lo
    worst = None
    nfail = ncheck = 0
    R0max = dispmax = 0.0
    while s < s_hi:
        bw, G = (bw1, g1) if s < split else (bw2, g2)
        e = min(s + bw, s_hi, split if s < split else s_hi)
        t1 = time.time()
        b = (conc1 if s < split else conc2).band(s, e)
        d = b['disp']
        Rj = b['R']
        R0max, dispmax = max(R0max, Rj[0].fhi()), max(dispmax, float(d))
        kfirst, klast = math.floor((s - d) / width), math.ceil(e / width)
        for k in [k for k in cells if k < kfirst]:
            del cells[k]
        bworst = None
        bfail = []
        k0 = kfirst
        while k0 < klast:
            ks = range(k0, min(k0 + G, klast))
            s_top = min(ks[-1] * width + width, e)
            lam = 1 - min(e, s_top + d)
            kn = X.group_numer(s_top, lam)
            for k in ks:
                c = cells.get(k)
                if c is None:
                    c = cells[k] = X.cell(k * width, (k + 1) * width)
                Kt = quartic_K(c, kn)
                fl = [(p * c.f['e1E'] - c.f['e0E'] / 2, p * c.f['e1L'] - c.f['e0L'] / 2) + tuple(math.sqrt(max(0.0, q * q * c.f['xx%d' % i] - 2 * q * c.f['xy%d' % i] + c.f['yy%d' % i])) for i in range(4))
                      for p, q in ((float(p), float(q)) for p, q in pairs)]
                for j in range(nchi):
                    R = Rj[j]
                    C4 = quartic_types(Kt, grid.rg[j])
                    if C4.hi < 0:
                        C4 = I(0, 0)
                    rf, x2a, x2b = R.fhi(), float(grid.x[j]) ** 2, float(grid.x[j + 1]) ** 2
                    w = [v.fhi() for v in grid.w3[j]]

                    def fval(i):
                        aE, aL, t0_, t1_, t2_, t3_ = fl[i]
                        return min(aE * (1 - x2a) + aL * x2a, aE * (1 - x2b) + aL * x2b) - rf * (t0_ * w[0] + t1_ * w[1] + t2_ * w[2] + t3_ * w[3])
                    st = 8
                    i = max(range(0, len(pairs), st), key=fval)
                    i = max(range(max(0, i - st + 1), min(len(pairs), i + st)), key=fval)
                    aE, aL = c.alpha(i)
                    th = c.theta(i)
                    lead = lead_lb(aE, aL, grid.x2[j], grid.x2[j + 1])
                    w3 = grid.w3[j]
                    C3 = (th[0] * w3[0] + th[1] * w3[1] + th[2] * w3[2] + th[3] * w3[3]).upper()
                    val = lead - R * C3 - R * R * C4
                    ncheck += 1
                    ok = lead.gt0() and val.gt0()
                    old = (c.f['e1E'] - c.f['e0E']) / 2, (c.f['e1L'] - c.f['e0L']) / 2
                    ol = max(old[0] * (1 - x2a) + old[1] * x2a, old[0] * (1 - x2b) + old[1] * x2b)
                    rel = val.flo() / ol
                    if bworst is None or rel < bworst[0]:
                        bworst = (rel, float(k * width), j / nchi, float(pairs[i][0]), float(pairs[i][1]), lead.flo() / ol, rf * C3.fhi() / ol, rf * rf * C4.fhi() / ol, rf)
                    if not ok:
                        nfail += 1
                        bfail.append((k, j))
            k0 += G
        log(' band [%.4f, %.4f] refs %d eta %.3f R(0) %.4f R(1) %.4f s-s_M %.5f | cells %d | margin %.4f at s_M %.5f chi %.4f (p,q)=(%.4f,%.4f): lead %.3f - cubic %.3f - quartic %.3f, R %.4f%s [%.0f s]' % (
            float(s), float(e), len(b['refs']), b['eta'], Rj[0].fhi(), Rj[-1].fhi(), float(d), klast - kfirst, *bworst, '  FAILS on %d (cell, chi)' % len(bfail) if bfail else '', time.time() - t1))
        if worst is None or bworst[0] < worst[0]:
            worst = bworst + (float(s), float(e))
        if bfail and o['stop'] == '1':
            log(' STOP at the first refused band')
            break
        s = e
    done = s >= s_hi
    status = 'ALL INEQUALITIES VERIFIED' if nfail == 0 and done else 'REFUSED: %d of %d (band, cell, chi) checks fail' % (nfail, ncheck)
    log(' n = %d: %s on [%s, %s]; checks %d; R(0) <= %.4f; s - s_M <= %.5f; count gap %.6f; smallest margin %.4f (band [%.4f, %.4f], s_M %.5f, chi %.4f); %.0f s' % (
        n, status, s_lo, s if not done else s_hi, ncheck, R0max, dispmax, gap, worst[0], worst[9], worst[10], worst[1], worst[2], time.time() - t0))
    if done and nfail == 0 and s_lo == F(2, 5):
        assert s_hi > 1 - F(1, n), 'the range ends before 1 - 1/n'
        log(' the bands cover [2/5, %s] and %s > 1 - 1/%d' % (s_hi, s_hi, n))
    return nfail == 0 and done


if __name__ == '__main__':
    pos, o = options(sys.argv[1:])
    assert __debug__, 'do not run with -O'
    ok = run(int(pos[0]), F(pos[1]), F(pos[2]), o, log=lambda *a: print(*a, flush=True))
    sys.exit(0 if ok else 1)
