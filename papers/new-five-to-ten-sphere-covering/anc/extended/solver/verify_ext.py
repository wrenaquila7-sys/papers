"""Extension of verify_sn.py: exit-range bootstrap (conc3.py, boot.py), node-wise majorants and conditioned graph
sums (part4.py).  Python standard library only.

Run:  /usr/bin/python3 -I -S verify_ext.py N S_LO S_HI [options]"""
from fractions import Fraction as F
import math
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import iv
for _a in sys.argv[1:]:
    if _a.startswith('--prec='):            # working precision in bits, set before any other module reads it
        iv.P = int(_a[7:])
        iv.ONE = 1 << iv.P
        iv.PI = iv._make_pi()
        iv.TWO_PI, iv.HALF_PI = iv.PI * 2, iv.PI.divint(2)
import fast
fast.install()
from iv import I, cv
from orth3 import FamP
from conc_paper import Regular
from conc2 import Mesh2
from conc3 import ConcentrationB
import minor
import graph4
from part3 import Expansion, ALL, quartic_K, quartic_tensor, lead_lb, OMEGA
from part4 import cond_ranges, quartic_cond, joint_bound, Majorants
import graph3
from verify_sn import part1
# zones for the complete runs: (upper end of s, width of the s_M cells, cells per group of numerators, largest band, order of the jets)
ZONES = [(F(1, 2), F(1, 3200), 8, F(1, 50), 12), (F(7, 10), F(1, 1600), 4, F(1, 50), 12), (F(4, 5), F(1, 1600), 2, F(1, 100), 10), (F(2), F(1, 3200), 2, F(1, 200), 8)]
OPT = dict(band='1/400', cell='1/3200', nchi='80', M='4000', ref='1', ncell='32000', K='8', group='2', pairstep='1/16', pairmax='6', J='220', gchi='', case2max='7/10', tests='1', boot='1', sharp='1', stop='0', prec='200', quartic='graph', pairs='on', nodes2='1', bandmin='', target='0.03', caps='1', cache='0', zones='0', route2='0.2')


def options(argv):
    o, pos = dict(OPT), []
    for a in argv:
        if a.startswith('--'):
            k, _, v = a[2:].partition('=')
            assert k in o, 'unknown option ' + k
            o[k] = v if v else '1'
        else:
            pos.append(a)
    return pos, o


def chi_groups(nchi):
    """boundaries of the groups of chi intervals that share numerators"""
    pts = [F(0), F(1, 20), F(1, 10), F(1, 8), F(3, 20), F(7, 40), F(1, 5), F(9, 40), F(1, 4), F(3, 10), F(2, 5), F(3, 5), F(1)]
    return [int(p * nchi) for p in pts]


def run(n, s_lo, s_hi, o, log=print):
    t0 = time.time()
    M, nchi, K = int(o['M']), int(o['nchi']), int(o['K'])
    width, bw, G = F(o['cell']), F(o['band']), int(o['group'])
    log('stdlib certificate, EXTENDED method: n = %d (S^%d), s in [%s, %s]; bands %s; s_M cells %s; chi 1/%d; mesh 1/%d; refs %s/%d; s cells 1/%s; jets of order %d; numerators per %d cells; bootstrap %s; sharp Theta %s; quartic by %s; %s bits' % (
        n, n - 1, s_lo, s_hi, bw, width, nchi, M, o['ref'], M, o['ncell'], K, G, 'on' if o['boot'] == '1' else 'off', 'on' if o['sharp'] == '1' else 'off', o['quartic'], o['prec']))
    pairs = minor.make_pairs([j * F(o['pairstep']) for j in range(int(F(o['pairmax']) / F(o['pairstep'])) + 1)]) if o['pairs'] == 'on' else [(F(1, 2), F(1, 6))]
    log(' minorants: %d pairs (p, q) proved for all real x' % len(pairs))
    if o['tests'] == '1':
        fast.self_test(log)
        minor.self_test(log)
        graph4.self_test(log)
        graph3.self_test(log)
    cache = os.path.join(HERE, '..', 'runs', 'fam_n%d_J%s_P%s.pickle' % (n, o['J'], o['prec'])) if o['cache'] == '1' else None
    fam = FamP(n, F(-1, n), F(975, 1000), int(o["J"]), cache=cache)
    reg = Regular(n, fam)
    gap = part1(n, reg, s_lo, s_hi, log)
    mesh = Mesh2(n, M, 1 - 2 * s_hi, log=lambda *a: None)
    conc = ConcentrationB(n, mesh, reg, int(o['ref']), int(o['ncell']), nchi)
    conc.sharp = o['sharp'] == '1'
    X = Expansion(n, fam, os.path.join(HERE, '..', 'pat'), K, pairs, log=log)
    xs = [F(j, nchi) for j in range(nchi + 1)]
    crs = [cond_ranges(n, xs[j], xs[j + 1]) for j in range(nchi)]
    fh = [{nm: max(r[q].fhi() for r in crs[j]) for q, nm in enumerate(ALL)} for j in range(nchi)]
    cb = [(1 - cv(x) * cv(x)).sqrt().upper() for x in xs[:-1]]
    w3 = []
    for j in range(nchi):
        c, y = cb[j], cv(xs[j + 1]).upper()
        w3.append(((c * c * c).upper(), (c * c * y * 3).upper(), (c * y * y * 3).upper(), (y * y * y).upper()))
    x2 = [cv(x * x) for x in xs]
    gb = chi_groups(nchi)
    log(' setup %.0f s' % (time.time() - t0))
    cells = {}

    capped = {}

    def cells_capped(j, a, yp, ym):
        """conditioned ranges for chi interval j when eps > a: entries in [-ym/a, yp/a] (caps rounded up to multiples of 1/64)"""
        if a == 0:
            key = (j, None, None)
        else:
            key = (j,) + tuple(F(math.ceil((y / a).fhi() * 64) , 64) for y in (yp, ym))
            assert all(cv(z).lo >= (y / a).hi for z, y in zip(key[1:], (yp, ym)))
            key = (j,) + tuple(min(z, F(1)) for z in key[1:])
        r = capped.get(key)
        if r is None:
            cl = cond_ranges(n, xs[j], xs[j + 1], None if key[1] is None else cv(key[1]), None if key[2] is None else cv(key[2]), cubic=True)
            fl = [([x.fhi() for x in q], [(x.flo(), x.fhi()) for x in t]) for q, t in cl]
            r = capped[key] = (cl, fl)
        return r

    def check_cell(c, j, R, Kl, maj, yp, ym):
        """(*) on one cell of s_M and one interval of chi for all 0 < eps <= R; returns (margin, p, q, lead, cubic, quartic, R) relative to the old leading term.
        First eps in (0, R] with the tensor cubic and the uncapped quartic; if that fails, a covering of (0, R] by intervals (a, b] with entry caps."""
        a2, b2_ = float(xs[j]) ** 2, float(xs[j + 1]) ** 2
        old = (c.f['e1E'] - c.f['e0E']) / 2, (c.f['e1L'] - c.f['e0L']) / 2
        ol = max(old[0] * (1 - a2) + old[1] * a2, old[0] * (1 - b2_) + old[1] * b2_)
        assert ol > 1.e-6, "nonpositive normalizer"
        rf = R.fhi()
        fl = c.fl
        lead_f = lambda i: min(fl[i][0] * (1 - a2) + fl[i][1] * a2, fl[i][0] * (1 - b2_) + fl[i][1] * b2_)

        def best_pair(f):
            i = max(range(0, len(pairs), 8), key=f)
            return max(range(max(0, i - 7), min(len(pairs), i + 8)), key=f)
        if o['quartic'] != 'tensor':
            C4 = quartic_cond(Kl, crs[j])
        if o['quartic'] != 'graph':
            Ct = quartic_tensor(X, c, maj.V, cb[j], cv(xs[j + 1]).upper())
            C4 = Ct if o['quartic'] == 'tensor' else C4.mini(Ct)
        if C4.hi < 0:
            C4 = I(0, 0)
        w = [v.fhi() for v in w3[j]]
        i = best_pair(lambda i: lead_f(i) - rf * (fl[i][2] * w[0] + fl[i][3] * w[1] + fl[i][4] * w[2] + fl[i][5] * w[3]))
        aE, aL = c.alpha(i)
        th = c.theta(i)
        lead = lead_lb(aE, aL, x2[j], x2[j + 1])
        C3 = (th[0] * w3[j][0] + th[1] * w3[j][1] + th[2] * w3[j][2] + th[3] * w3[j][3]).upper()
        val = lead - R * C3 - R * R * C4
        res = (val.flo() / ol, float(pairs[i][0]), float(pairs[i][1]), lead.flo() / ol, rf * C3.fhi() / ol, rf * rf * C4.fhi() / ol, rf)
        if (lead.gt0() and val.gt0() and res[0] > float(o['route2'])) or o['caps'] != '1' or o['quartic'] == 'tensor':
            return res if lead.gt0() and val.gt0() else (min(res[0], 0.0),) + res[1:]
        # covering by intervals (a, b]
        Kf = [k.fhi() for k in Kl]
        b, bf = R, rf
        worst = None
        for _ in range(12):
            got = None
            for ratio in (0, F(1, 2), F(7, 10), F(17, 20), F(19, 20)):
                a = F(0) if ratio == 0 else F(int(bf * float(ratio) * 10 ** 6), 10 ** 6)
                cl, fr = cells_capped(j, cv(a) if a else 0, yp, ym) if a else cells_capped(j, 0, yp, ym)

                def f(i):
                    q = float(pairs[i][1])
                    cu = [q * x - y for x, y in c.f3]
                    m = 0.0
                    for rq, rc in fr:
                        z = bf * bf * sum(k * h for k, h in zip(Kf, rq)) - bf * sum(min(k * lo, k * hi) for k, (lo, hi) in zip(cu, rc))
                        if z > m:
                            m = z
                    return lead_f(i) - m
                i = best_pair(f)
                aE, aL = c.alpha(i)
                lead = lead_lb(aE, aL, x2[j], x2[j + 1])
                val = lead - joint_bound(Kl, c.cubic(i), b, cl)
                if lead.gt0() and val.gt0():
                    got = (val.flo() / ol, float(pairs[i][0]), float(pairs[i][1]), lead.flo() / ol, (lead - val).fhi() / ol, 0.0, bf)
                    break
            if got is None:
                r = (min(val.flo() / ol, 0.0), float(pairs[i][0]), float(pairs[i][1]), lead.flo() / ol, (lead - val).fhi() / ol, 0.0, bf)
                return r if res[0] <= 0 else res
            if worst is None or got[0] < worst[0]:
                worst = got
            if a == 0:
                break
            b, bf = cv(a), float(a)
        else:
            return (0.0,) + res[1:]
        return worst if worst[0] > res[0] else res

    def do_band(s, e, z=None):
        """checks (*) on the band [s, e]; returns (worst, number of failing checks, number of checks, largest R, text)"""
        t1 = time.time()
        width, G, X.K = (z[1], z[2], z[4]) if zones else (F(o['cell']), int(o['group']), K)
        if n <= 30:
            b = conc.band(s, e, iters=10 if o['boot'] == '1' else 0)
        else:
            b = conc.band(s, e, iters=14 if o['boot'] == '1' else 0, group=1, tol=0.0005)
        Rj = b['R']
        klast = math.ceil(e / width)
        maj = Majorants(X, nchi)
        bworst, bfail, n2tot, ntot, nch = None, 0, 0, 0, 0
        t2 = time.time()
        for ga, gz in zip(gb, gb[1:]):
            js = range(ga, gz)
            d = max(b['dj'][j] for j in js)
            eps = max((Rj[j] for j in js), key=lambda v: v.hi)
            jm = (ga + gz) // 2
            use2 = o['nodes2'] == '1' and eps.hi < cv(F(o['case2max'])).lo
            kfirst = math.floor((s - d) / width)
            k1 = klast                       # groups of cells aligned from the top, shared between the chi groups
            while k1 > kfirst:
                k0 = max(kfirst, k1 - G)
                s_top = min(k1 * width, e)
                dq = F(math.ceil(d * 1600), 1600)       # delta rounded up, so that lam' takes few values
                lam = 1 - min(e, s_top + dq)
                kn, n2 = maj.combine(s_top, lam, eps, xs[ga], xs[gz], fh[jm], use2)
                n2tot += n2
                ntot += len(OMEGA) - 1
                for k in range(k0, k1):
                    c = cells.get((width, k, X.K))
                    if c is None:
                        c = cells[width, k, X.K] = X.cell(k * width, (k + 1) * width)
                        c.fl = [(p * c.f['e1E'] - c.f['e0E'] / 2, p * c.f['e1L'] - c.f['e0L'] / 2) + tuple(math.sqrt(max(0.0, q * q * c.f['xx%d' % i] - 2 * q * c.f['xy%d' % i] + c.f['yy%d' % i])) for i in range(4))
                                for p, q in ((float(p), float(q)) for p, q in pairs)]
                    Kt = quartic_K(c, kn)
                    Kl = [Kt[nm] for nm in ALL]
                    # entries of Y: p_i.p_j in [1 - 2 s_T, 1), so -mu < y_ij <= 2 s_T - mu
                    yp = cv(2 * e - F(n, n - 1) * k * width).upper()
                    ym = cv(F(n, n - 1) * min(e, (k + 1) * width)).upper()
                    for j in js:
                        r = check_cell(c, j, Rj[j], Kl, maj, yp, ym)
                        nch += 1
                        if bworst is None or r[0] < bworst[0]:
                            bworst = (r[0], float(k * width), j / nchi) + r[1:]
                        if not r[0] > 0:
                            bfail += 1
                k1 = k0
        Rm = max(x.fhi() for x in Rj)
        jj = nchi * 3 // 20
        txt = 'refs %d R(0) %.4f->%.4f R(.15) %.4f->%.4f delta %.5f..%.5f cmin(.15) %.3f | (ii) at %d/%d nodes | margin %.4f at s_M %.5f chi %.4f (p,q)=(%.4f,%.4f): lead %.3f - cubic %.3f - quartic %.3f, R %.4f%s [%.0f+%.0f s]' % (
            len(b['refs']), b['R0'][0].fhi(), Rj[0].fhi(), b['R0'][jj].fhi(), Rj[jj].fhi(), float(min(b['dj'])), float(b['disp']), b['imj'][jj] / M,
            n2tot, ntot, *bworst, '  FAILS on %d' % bfail if bfail else '', t2 - t1, time.time() - t2)
        return bworst, bfail, nch, Rm, txt

    worst, nfail, ncheck, Rmax = None, 0, 0, 0.0
    zones = o['zones'] == '1'
    s, w, wmin = s_lo, bw, F(o['bandmin'] or o['band'])
    if zones:
        w, wmin = ZONES[0][3], F(1, 1600)
    target = float(o['target'])
    nb = 0
    while s < s_hi:
        z = next(z for z in ZONES if s < z[0]) if zones else None
        top = bw
        if zones:
            top = z[3]
            w = min(w, top)
        e = min(s + w, s_hi, z[0] if zones else s_hi)
        try:
            r = do_band(s, e, z)
        except AssertionError as ex:
            r = None
            txt = 'hypothesis refused: %s' % (ex,)
        if (r is None or r[1] or r[0][0] < target) and w > wmin:
            w = w / 2
            log('   [%.5f, %.5f] refused or below the target margin (%s); band width -> %s' % (float(s), float(e), txt if r is None else '%.4f' % r[0][0], w))
            continue
        if r is None:
            log(' band [%.5f, %.5f] %s' % (float(s), float(e), txt))
            nfail += 1
        else:
            bworst, bfail, nch, Rm, txt = r
            log(' band [%.5f, %.5f] %s' % (float(s), float(e), txt))
            ncheck += nch
            nfail += bfail
            Rmax = max(Rmax, Rm)
            if worst is None or bworst[0] < worst[0]:
                worst = bworst + (float(s), float(e))
        nb += 1
        s = e
        if nfail and o['stop'] == '1':
            log(' STOP at the first refused band')
            break
        if r is not None and not r[1] and r[0][0] > 3 * target and w < top:
            w = w * 2
        for k in [k for k in cells if k[0] * k[1] < s - F(3, 100)]:
            del cells[k]
    done = s >= s_hi
    status = 'ALL INEQUALITIES VERIFIED' if nfail == 0 and done else 'REFUSED: %d of %d (band, cell, chi) checks fail' % (nfail, ncheck)
    log(' n = %d (extended method): %s on [%s, %s]; %d bands, checks %d; R <= %.4f; count gap %.6f; smallest margin %.4f (band [%.5f, %.5f], s_M %.5f, chi %.4f); %.0f s' % (
        n, status, s_lo, s_hi if done else s, nb, ncheck, Rmax, gap, worst[0], worst[9], worst[10], worst[1], worst[2], time.time() - t0))
    if done and nfail == 0 and s_lo == F(2, 5):
        assert s_hi > 1 - F(1, n), 'the range ends before 1 - 1/n'
        log(' the bands cover [2/5, %s] and %s > 1 - 1/%d' % (s_hi, s_hi, n))
    return nfail == 0 and done


if __name__ == '__main__':
    pos, o = options(sys.argv[1:])
    assert __debug__, 'do not run with -O'
    ok = run(int(pos[0]), F(pos[1]), F(pos[2]), o, log=lambda *a: print(*a, flush=True))
    sys.exit(0 if ok else 1)
