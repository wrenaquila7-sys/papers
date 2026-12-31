import sys, os, json, time
import numpy as np
from ia import IV, J, PI, atan as iatan, sin as isin
from slack import evaluate, phi
from ia import gsin, gcos, gatan, gsqrt, gsqr
K = int(sys.argv[1]) if len(sys.argv) > 1 else 8
N_HALF = np.array([float(v) for v in sys.argv[2:5]]) if len(sys.argv) > 4 else np.array([0.001, 0.001, 0.001])
from certs32 import load_all
import consts32
specs, meta = load_all()
spec = specs[1]
R0 = consts32.R0
x0 = consts32.X0
z0 = [R0, x0, IV(np.float64(0.5))]
c = np.array([float(R0.mid()[0]), float(x0.mid()[0]), 0.5])
Nlo = c - N_HALF
Nhi = c + N_HALF
inside = all((float(np.ravel(z0[k].lo)[0]) > Nlo[k] and float(np.ravel(z0[k].hi)[0]) < Nhi[k] for k in range(3)))
print('z0 enclosure: R0 [%.17g, %.17g], x0 [%.17g, %.17g], y0 = 0.5; N = [%s, %s]; z0 in interior of N: %s' % (R0.lo[0], R0.hi[0], x0.lo[0], x0.hi[0], Nlo.tolist(), Nhi.tolist(), inside))
assert inside
Jz = [J.var(IV(np.ravel(z0[k].lo)[:1], np.ravel(z0[k].hi)[:1]) if k < 2 else IV(np.array([0.5])), k, 3, 1) for k in range(3)]
L0, ok0 = evaluate(spec, *Jz)
print('consistency at z0: slack in [%.3e, %.3e]; grad in %s' % (L0.v.lo[0], L0.v.hi[0], [(float(g.lo[0]), float(g.hi[0])) for g in L0.g]))
assert bool(ok0.all()), 'formula branch not valid at z0'
assert L0.v.lo[0] <= 0.0 <= L0.v.hi[0], 'slack enclosure at z0 does not contain 0'
assert all((g.lo[0] <= 0.0 <= g.hi[0] for g in L0.g)), 'gradient enclosure at z0 does not contain 0'
assert L0.v.hi[0] - L0.v.lo[0] < 1e-11 and all((g.hi[0] - g.lo[0] < 1e-10 for g in L0.g)), 'z0 enclosures unexpectedly wide'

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
res = dict(N_lo=Nlo.tolist(), N_hi=Nhi.tolist(), subdiv=K, n_sub=int(len(lo)), all_ok=bool(ok.all()), tables_vanish=bool(zero.all()), hessian_PD=bool(pd.all()), min_m1=float(m1.lo.min()), min_m2=float(m2.lo.min()), min_m3=float(m3.lo.min()), z0_R=[float(R0.lo[0]), float(R0.hi[0])], z0_x=[float(x0.lo[0]), float(x0.hi[0])], seconds=time.time() - t0)
print(json.dumps(res))
print('tables vanish on all %d sub-boxes: %s | Hessian enclosure PD on all: %s (min lower bounds of minors %.3e %.3e %.3e) | %.1f s' % (len(lo), zero.all(), pd.all(), m1.lo.min(), m2.lo.min(), m3.lo.min(), time.time() - t0))
import hashlib
res['cert_sha256'] = hashlib.sha256(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'cert32_C.json'), 'rb').read()).hexdigest()
if zero.all() and pd.all() and ok.all():
    json.dump(dict(lo=Nlo.tolist(), hi=Nhi.tolist(), note='W2 box: k = 1 slack >= 0 on N with equality only at z0 (v2_local32.py, v3)', v2=res), open('N_box32.json', 'w'), indent=1)
    print('wrote N_box32.json')
else:
    bad = np.where(~(zero & pd & ok))[0][:10]
    for b in bad:
        print('  sub-box', lo[b].tolist(), hi[b].tolist(), 'zero', bool(zero[b]), 'pd', bool(pd[b]), 'm', float(m1.lo[b]), float(m2.lo[b]), float(m3.lo[b]))
    sys.exit(1)
