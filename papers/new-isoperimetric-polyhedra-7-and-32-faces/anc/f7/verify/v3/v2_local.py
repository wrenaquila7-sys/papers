import sys, json, time, os
import numpy as np
from ia import IV, J, PI, atan as iatan, sin as isin
from certs import load_spec, bip_constants
from slack import evaluate, phi
from ia import gsin, gcos, gatan, gsqrt, gsqr
K = int(sys.argv[1]) if len(sys.argv) > 1 else 8
N_HALF = np.array([float(v) for v in sys.argv[2:5]]) if len(sys.argv) > 4 else np.array([0.01, 0.006, 0.012])
spec, meta = load_spec('bip', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'bip_cert.json'))
s5 = IV(np.float64(5.0)).sqrt()
tR0 = s5 - 1.0
R0 = iatan(tR0)
sinR0 = tR0 / (1.0 + tR0.sqr()).sqrt()
sin_pi5 = isin(PI / 5.0)
w = sin_pi5 / sinR0
ha = iatan(w / (1.0 - w.sqr()).sqrt())
x0 = ha / PI
z0 = [R0, x0, IV(np.float64(0.5))]
c = np.array([float(R0.mid()[()]), float(x0.mid()[()]), 0.5])
Nlo = c - N_HALF
Nhi = c + N_HALF
inside = all((float(z0[k].lo) > Nlo[k] and float(z0[k].hi) < Nhi[k] for k in range(3)))
print('z0 enclosure: R0 [%.17g, %.17g], x0 [%.17g, %.17g], y0 = 0.5; N = [%s, %s]; z0 in interior of N: %s' % (R0.lo, R0.hi, x0.lo, x0.hi, Nlo.tolist(), Nhi.tolist(), inside))
assert inside
Jz = [J.var(z0[k] if k < 2 else IV(np.float64(0.5)), k, 3, 1) for k in range(3)]
L0, ok0 = evaluate(spec, *Jz)
print('consistency at z0: slack in [%.3e, %.3e]; grad in %s' % (L0.v.lo, L0.v.hi, [(float(g.lo), float(g.hi)) for g in L0.g]))
assert ok0.all() and float(L0.v.lo) <= 0.0 <= float(L0.v.hi), 'slack enclosure at z0 does not contain 0'
assert all((float(g.lo) <= 0.0 <= float(g.hi) for g in L0.g)), 'gradient enclosure at z0 does not contain 0'
assert all((float(L0.v.hi - L0.v.lo) < 1e-10 for _ in [0])) and all((float(g.hi - g.lo) < 1e-10 for g in L0.g)), 'z0 enclosures unexpectedly wide'

def slack_noTables(R, X, Y, zero_check):
    hA = X * PI
    oneX = 1.0 - X
    hB = oneX * Y * PI
    hC = oneX * (1.0 - Y) * PI
    sR, cR = (gsin(R), gcos(R))
    sR2 = gsqr(sR)
    tau_sum = None
    ph = []
    okall = None
    zero = None
    for k, h in enumerate((hA, hB, hC)):
        p, ok, v, u = phi(h, cR)
        sig = sR * v
        ce2 = 1.0 - gsqr(sig)
        ce = gsqrt(ce2)
        t = sig / ce
        th = gatan(t) * 2.0
        s = sR / cR * (u / ce)
        zk = spec.tables[k].zero_on(th.v, (s * float(spec.signs[k])).v)
        zero = zk if zero is None else zero & zk
        term = u * v / ce2
        tau_sum = term if tau_sum is None else tau_sum + term
        ph.append(p)
        okall = ok if okall is None else okall & ok
    tau = sR2 / cR * tau_sum / 3.0
    L = tau - spec.c
    for k in range(3):
        L = L - (PI - ph[(k + 1) % 3] - ph[(k + 2) % 3]) * spec.lam[k]
    return (L, okall, zero)
t0 = time.time()
edges = [np.linspace(Nlo[k], Nhi[k], K + 1) for k in range(3)]
I, Jj, Kk = np.meshgrid(np.arange(K), np.arange(K), np.arange(K), indexing='ij')
lo = np.stack([edges[0][I.ravel()], edges[1][Jj.ravel()], edges[2][Kk.ravel()]], 1)
hi = np.stack([edges[0][I.ravel() + 1], edges[1][Jj.ravel() + 1], edges[2][Kk.ravel() + 1]], 1)
Jv = [J.var(IV(lo[:, k], hi[:, k]), k, 3, 2) for k in range(3)]
L, ok, zero = slack_noTables(*Jv, zero_check=True)
H = L.h
m1 = H[0][0]
m2 = H[0][0] * H[1][1] - H[0][1] * H[1][0]
m3 = H[0][0] * (H[1][1] * H[2][2] - H[1][2] * H[2][1]) - H[0][1] * (H[1][0] * H[2][2] - H[1][2] * H[2][0]) + H[0][2] * (H[1][0] * H[2][1] - H[1][1] * H[2][0])
pd = (m1.lo > 0) & (m2.lo > 0) & (m3.lo > 0)
res = dict(N_lo=Nlo.tolist(), N_hi=Nhi.tolist(), subdiv=K, n_sub=int(len(lo)), all_ok=bool(ok.all()), tables_vanish=bool(zero.all()), hessian_PD=bool(pd.all()), min_m1=float(m1.lo.min()), min_m2=float(m2.lo.min()), min_m3=float(m3.lo.min()), z0_R=[float(R0.lo), float(R0.hi)], z0_x=[float(x0.lo), float(x0.hi)], seconds=time.time() - t0)
print(json.dumps(res))
print('tables vanish on all %d sub-boxes: %s | Hessian enclosure PD on all: %s (min lower bounds of minors %.3e %.3e %.3e) | %.1f s' % (len(lo), zero.all(), pd.all(), m1.lo.min(), m2.lo.min(), m3.lo.min(), time.time() - t0))
if zero.all() and pd.all() and ok.all():
    json.dump(dict(lo=Nlo.tolist(), hi=Nhi.tolist(), note='V2 box: slack >= 0 on N with equality only at z0 (v2_local.py)', v2=res), open('N_box.json', 'w'), indent=1)
    print('wrote N_box.json')
else:
    bad = np.where(~(zero & pd & ok))[0][:10]
    for b in bad:
        print('  sub-box', lo[b].tolist(), hi[b].tolist(), 'zero', bool(zero[b]), 'pd', bool(pd[b]), 'm', float(m1.lo[b]), float(m2.lo[b]), float(m3.lo[b]))
