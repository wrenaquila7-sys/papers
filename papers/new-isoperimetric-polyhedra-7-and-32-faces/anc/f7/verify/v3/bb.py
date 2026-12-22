import sys, os, time, json
import numpy as np
from ia import IV, PI
from slack import Spec, evaluate, box_vars
from certs import load_spec
KIND, ARG, OUT = (sys.argv[1], sys.argv[2], sys.argv[3])
BATCH = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
MINW = float(sys.argv[5]) if len(sys.argv) > 5 else 2.0 ** (-30)
spec, meta = load_spec(KIND, ARG)
RMAXF = float((PI * meta['RMAX_deg_num'] / (180.0 * meta['RMAX_deg_den'])).hi)
NBOX = meta.get('N_box')
import hashlib

def _sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()
_here = os.path.dirname(os.path.abspath(__file__))
_used = [os.path.join(_here, f) for f in ('ia.py', 'tables.py', 'slack.py', 'certs.py', 'bb.py')] + [os.path.abspath(ARG)]
if NBOX is not None:
    _nb = json.load(open(os.path.join(_here, 'N_box.json')))
    _v2 = _nb['v2']
    assert _v2['all_ok'] and _v2['tables_vanish'] and _v2['hessian_PD'], 'N_box.json does not carry a passing V2 record'
    assert list(_nb['lo']) == list(_v2['N_lo']) and list(_nb['hi']) == list(_v2['N_hi']), 'N_box.json box differs from its V2 record'
    assert np.all(NBOX[0] == np.array(_nb['lo'])) and np.all(NBOX[1] == np.array(_nb['hi']))
    _used.append(os.path.join(_here, 'N_box.json'))
logf = open(OUT + '.log', 'a')

def log(*a):
    s = ' '.join((str(x) for x in a))
    print(s, flush=True)
    logf.write(s + '\n')
    logf.flush()
log('=== bb %s %s -> %s | start %s | RMAXF %.17g | BATCH %d MINW %.3g | N box %s' % (KIND, ARG, OUT, time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime()), RMAXF, BATCH, MINW, None if NBOX is None else (list(NBOX[0]), list(NBOX[1]))))
for _p in _used:
    log('  sha256 %s  %s' % (_sha(_p), _p))

def lower_bounds(lo, hi):
    hiE = hi.copy()
    hiE[:, 0] = np.minimum(hi[:, 0], RMAXF)
    Jv = box_vars(lo, hiE, 1)
    LJ, ok = evaluate(spec, *Jv)
    g = LJ.g
    rl, rh = (lo.copy(), hiE.copy())
    for k in range(3):
        pos = g[k].lo >= 0
        neg = g[k].hi <= 0
        rh[:, k] = np.where(pos, lo[:, k], rh[:, k])
        rl[:, k] = np.where(neg, hiE[:, k], rl[:, k])
    c = 0.5 * (rl + rh)
    c = np.minimum(np.maximum(c, rl), rh)
    Lc, okc = evaluate(spec, IV(c[:, 0]), IV(c[:, 1]), IV(c[:, 2]))
    tot = Lc
    for k in range(3):
        D = IV(np.nextafter(rl[:, k] - c[:, k], -np.inf), np.nextafter(rh[:, k] - c[:, k], np.inf))
        D = IV(np.minimum(D.lo, 0.0), np.maximum(D.hi, 0.0))
        tot = tot + g[k] * D
    with np.errstate(invalid='ignore'):
        lb = np.where(ok & okc, np.maximum(tot.lo, LJ.v.lo), -np.inf)
    lb = np.where(np.isnan(lb), -np.inf, lb)
    mag = np.stack([np.maximum(np.abs(g[k].lo), np.abs(g[k].hi)) * (hiE[:, k] - lo[:, k]) for k in range(3)], 1)
    mag = np.where(np.isfinite(mag), mag, 1e+300)
    return (lb, mag, Lc)
r_edges = np.arange(0, 22) / 16.0
xy_edges = np.arange(0, 33) / 32.0
I, Jx, K = np.meshgrid(np.arange(21), np.arange(32), np.arange(32), indexing='ij')
lo0 = np.stack([r_edges[I.ravel()], xy_edges[Jx.ravel()], xy_edges[K.ravel()]], 1)
hi0 = np.stack([r_edges[I.ravel() + 1], xy_edges[Jx.ravel() + 1], xy_edges[K.ravel() + 1]], 1)
keep = lo0[:, 0] <= RMAXF
pend_lo, pend_hi = (lo0[keep], hi0[keep])
n_outside = int((~keep).sum())
vol_out = float(np.sum(np.prod(hi0[~keep] - lo0[~keep], 1)))
drop_lo, drop_hi = ([lo0[~keep]], [hi0[~keep]])
acc_lo, acc_hi, acc_lb, acc_flag = ([], [], [], [])
fail_lo, fail_hi, fail_c = ([], [], [])
t0 = time.time()
it = 0
nevals = 0
while len(pend_lo):
    blo, bhi = (pend_lo[:BATCH], pend_hi[:BATCH])
    pend_lo, pend_hi = (pend_lo[BATCH:], pend_hi[BATCH:])
    inN = np.zeros(len(blo), bool)
    if NBOX is not None:
        inN = np.all(blo >= NBOX[0], 1) & np.all(bhi <= NBOX[1], 1)
    lb = np.full(len(blo), -np.inf)
    mag = np.ones((len(blo), 3))
    Lc_mid = np.full(len(blo), np.nan)
    Lc_hi = np.full(len(blo), np.inf)
    ev = ~inN
    if ev.any():
        lb_e, mag_e, Lc = lower_bounds(blo[ev], bhi[ev])
        lb[ev] = lb_e
        mag[ev] = mag_e
        Lc_mid[ev] = Lc.mid()
        Lc_hi[ev] = Lc.hi
        nevals += int(ev.sum())
    good = (lb > 0) | inN
    acc_lo.append(blo[good])
    acc_hi.append(bhi[good])
    acc_lb.append(np.where(inN[good], np.nan, lb[good]))
    acc_flag.append(np.where(inN[good], 2, 1).astype(np.uint8))
    bad = ~good
    if bad.any():
        flo, fhi, fm = (blo[bad], bhi[bad], mag[bad])
        wid = fhi - flo
        tiny = np.all(wid <= MINW, 1) | (Lc_hi[bad] < 0)
        if tiny.any():
            fail_lo.append(flo[tiny])
            fail_hi.append(fhi[tiny])
            fail_c.append(Lc_mid[bad][tiny])
        flo, fhi, fm = (flo[~tiny], fhi[~tiny], fm[~tiny])
        fm = np.where(fhi - flo > MINW, fm, -1.0)
        k = np.argmax(fm, 1)
        mid = 0.5 * (flo[np.arange(len(flo)), k] + fhi[np.arange(len(flo)), k])
        l1, h1, l2, h2 = (flo.copy(), fhi.copy(), flo.copy(), fhi.copy())
        h1[np.arange(len(flo)), k] = mid
        l2[np.arange(len(flo)), k] = mid
        nl = np.vstack([l1, l2])
        nh = np.vstack([h1, h2])
        ins = nl[:, 0] <= RMAXF
        n_outside += int((~ins).sum())
        vol_out += float(np.sum(np.prod(nh[~ins] - nl[~ins], 1)))
        drop_lo.append(nl[~ins])
        drop_hi.append(nh[~ins])
        pend_lo = np.vstack([nl[ins], pend_lo])
        pend_hi = np.vstack([nh[ins], pend_hi])
    it += 1
    if it % 10 == 0 or not len(pend_lo):
        nacc = sum((len(a) for a in acc_lo))
        mlb = min([np.nanmin(a) for a in acc_lb if np.any(np.isfinite(a))] or [np.inf])
        log('  it %d | evaluated %d | accepted %d | pending %d | failures %d | min proved lb %.4e | %.0fs' % (it, nevals, nacc, len(pend_lo), sum((len(a) for a in fail_lo)), mlb, time.time() - t0))
A_lo = np.vstack(acc_lo)
A_hi = np.vstack(acc_hi)
A_lb = np.concatenate(acc_lb)
A_fl = np.concatenate(acc_flag)
F_lo = np.vstack(fail_lo) if fail_lo else np.zeros((0, 3))
F_hi = np.vstack(fail_hi) if fail_hi else np.zeros((0, 3))
F_c = np.concatenate(fail_c) if fail_c else np.zeros(0)
D_lo = np.vstack(drop_lo)
D_hi = np.vstack(drop_hi)
A_lo = np.vstack([A_lo, D_lo])
A_hi = np.vstack([A_hi, D_hi])
A_lb = np.concatenate([A_lb, np.full(len(D_lo), np.nan)])
A_fl = np.concatenate([A_fl, np.zeros(len(D_lo), np.uint8)])
vol = np.sum(np.prod(A_hi - A_lo, 1)) + np.sum(np.prod(F_hi - F_lo, 1))
np.savez_compressed(OUT + '.npz', lo=A_lo, hi=A_hi, lb=A_lb, flag=A_fl, fail_lo=F_lo, fail_hi=F_hi, fail_center_slack=F_c, rmaxf=RMAXF, kind=KIND, arg=ARG, nbox_lo=NBOX[0] if NBOX is not None else np.zeros(0), nbox_hi=NBOX[1] if NBOX is not None else np.zeros(0))
proved = A_fl == 1
log('DONE %s | boxes accepted %d (by bound %d, inside N %d, dropped R > RMAX %d) | failures %d | evaluations %d | dropped outside R > RMAX: %d | min proved lower bound %.6e | volume of accepted + failed + dropped boxes %.12f (must be 21/16 = %.12f) | %.0f s | file %s.npz (%.1f MB)' % (KIND + ':' + ARG, len(A_lo), int(proved.sum()), int((A_fl == 2).sum()), int((A_fl == 0).sum()), len(F_lo), nevals, n_outside, np.min(A_lb[proved]) if proved.any() else np.nan, vol, 21 / 16.0, time.time() - t0, OUT, os.path.getsize(OUT + '.npz') / 1000000.0))
log('table clip hits (theta or s beyond the node range; 0 means the clipping convention is never used on the domain): %s' % [t.clip_hits for t in spec.tables])
if len(F_lo):
    for i in range(min(20, len(F_lo))):
        log('  FAILED box lo %s hi %s slack at centre %.6e' % (F_lo[i].tolist(), F_hi[i].tolist(), F_c[i]))
logf.close()
