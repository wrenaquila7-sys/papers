"""local_t0.py -- the tight point of an inequality (the bipyramid triangle T0', or T0 for the thirty-two-face type k = 1) in the
chart (R, y0, y1), and the local box N.

Proof of 'slack >= 0 on N, = 0 only at z0' (standard): N convex, z0 in N, slack(z0) = 0 and grad slack(z0) = 0 EXACTLY (identities
proved in the paper: by definition of the constants for T0, by the computation of lam_P, lam_E, c_0 for T0'; printed here to 256 bits), tables identically 0 on N, and the interval Hessian of the smooth part PD on every sub-box of a cover of N.
Then slack(z) = (z - z0)^T [int_0^1 (1-t) H(z0 + t (z - z0)) dt] (z - z0) > 0 for z != z0.

usage: local_t0.py bip|f32 <half-width exponent e (N = dyadic box ~ z0 +- 2^-e)> <subdivision exponent m (2^m per side)> <out.json>
"""
import sys, json, time, itertools
from flint import arb, ctx
import ivcore as C
import ivhess as H2
import load_certs as L

which = sys.argv[1]
e = int(sys.argv[2])
m = int(sys.argv[3])
out = sys.argv[4]


def z0_from_angles(A, B, Cc):
    """circle coordinates (R, y0, y1, y2) of the spherical triangle with angles A, B, C at corners 0, 1, 2:
    S = (A+B+C)/2, cot^2 R = cos(S-A) cos(S-B) cos(S-C) / (-cos S), beta_k = S - alpha_k, cot h_k = cos R tan beta_k (beta_k > 0 here)."""
    S = (A + B + Cc) / 2
    cot2 = (S - A).cos() * (S - B).cos() * (S - Cc).cos() / (-(S.cos()))
    R = (1 / cot2.sqrt()).atan()
    ys = []
    for al in (A, B, Cc):
        beta = S - al
        assert beta > 0
        h = (1 / (R.cos() * beta.tan())).atan()
        ys.append(h / C.pi())
    return R, ys


ctx.prec = 256
if which == 'bip':
    A = 2 * C.pi() / 5; B = C.pi() / 2; Cc = C.pi() / 2
    R0, ys = z0_from_angles(A, B, Cc)
    ineq_hi, _, _ = L.load_bip()   # constants computed at prec 256
    target_sides = [2 * C.pi() / 5, C.pi() / 2, C.pi() / 2]
elif which == 'f32':
    import load_certs32 as L32
    A = 2 * C.pi() / 5; B = C.pi() / 3; Cc = C.pi() / 3
    R0, ys = z0_from_angles(A, B, Cc)
    ineq_hi, _ = L32.load_type(1, 'R0')
    target_sides = None
else:
    raise SystemExit(which)

report = {'which': which}
report['sum_y_minus_1'] = str(ys[0] + ys[1] + ys[2] - 1)
assert (ys[0] + ys[1] + ys[2] - 1).contains(0)
g = C.geom(R0, ys[0], ys[1])
report['angles'] = [str(a) for a in g['alpha']]
report['sides'] = [str(t) for t in g['theta']]
report['s'] = [str(x) for x in g['s']]
report['tau'] = str(g['tau'])
for k, al in enumerate((A, B, Cc)):
    assert (g['alpha'][k] - al).contains(0), ('angle', k)
if target_sides:
    for k in range(3):
        assert (g['theta'][k] - target_sides[k]).contains(0), ('side', k)
sl = ineq_hi.point(R0, ys[0], ys[1])
report['slack_z0'] = str(sl)
# gradient at z0 (AD at a point), and the Hessian at z0
Rv = C.AD(R0, [C.ONE, C.ZERO, C.ZERO]); Y0 = C.AD(ys[0], [C.ZERO, C.ONE, C.ZERO]); Y1 = C.AD(ys[1], [C.ZERO, C.ZERO, C.ONE])
val, grad, tz = ineq_hi.box(R0, ys[0], ys[1])
report['grad_z0'] = [str(x) for x in grad]
report['tables_zero_at_z0'] = tz
f2 = H2.smooth_hessian(ineq_hi, R0, ys[0], ys[1])
Hm = [[float(f2.H[i][j].mid()) for j in range(3)] for i in range(3)]
import numpy as np
report['hessian_z0'] = Hm
report['hessian_z0_eig'] = [float(x) for x in np.linalg.eigvalsh(np.array(Hm))]
print(json.dumps(report, indent=1))

# ---- the box N: dyadic, contains z0 in its interior; tables vanish on N; Hessian PD on a 2^m-per-side cover of N
ctx.prec = 64
ineq = L.load_bip()[0] if which == 'bip' else L32.load_type(1, 'R0')[0]
half = 2 ** (-e)
SH = e + 4  # grid of the box corners: multiples of 2^-(e+4)
def dy(x):
    return int(float(x.mid()) * 2 ** SH)
z0m = [R0, ys[0], ys[1]]
lo = [dy(z) - 2 ** 4 for z in z0m]
hi = [dy(z) + 2 ** 4 for z in z0m]
Nb = {k: ([lo[i], SH], [hi[i], SH]) for i, k in enumerate(('R', 'y0', 'y1'))}
ctx.prec = 256
for i, z in enumerate(z0m):
    assert arb(lo[i]) / arb(2) ** SH < z < arb(hi[i]) / arb(2) ** SH   # z0 strictly inside (rigorous)
ctx.prec = 64
box = [arb(lo[i]) / arb(2) ** SH for i in range(3)], [arb(hi[i]) / arb(2) ** SH for i in range(3)]
boxiv = [box[0][i].union(box[1][i]) for i in range(3)]
van = H2.tables_vanish(ineq, *boxiv)
print('tables vanish on N:', van, flush=True)
t0 = time.time()
K = 2 ** m
okall = True
minm = [None, None, None]
nsub = 0
nfail = 0
for idx in itertools.product(range(K), repeat=3):
    sub = []
    for i in range(3):
        a = box[0][i] + (box[1][i] - box[0][i]) * idx[i] / K
        b = box[0][i] + (box[1][i] - box[0][i]) * (idx[i] + 1) / K
        sub.append(a.union(b))
    f2 = H2.smooth_hessian(ineq, *sub)
    ok, mins = H2.pd_3x3(f2.H)
    nsub += 1
    for i in range(3):
        lv = float(mins[i].lower())
        minm[i] = lv if minm[i] is None else min(minm[i], lv)
    if not ok:
        okall = False
        nfail += 1
        if nfail <= 5:
            print('PD FAIL on sub-box', idx, [str(x) for x in mins], flush=True)
dt = time.time() - t0
res = {'N': Nb, 'N_float': [[float(box[0][i]), float(box[1][i])] for i in range(3)], 'tables_vanish_on_N': van, 'subdiv_per_side': K,
       'n_sub': nsub, 'pd_all': okall, 'n_pd_fail': nfail, 'min_minor_lower_bounds': minm, 'seconds': round(dt, 1),
       'z0': [str(z) for z in z0m], 'local': report,
       'finished_utc': time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime())}
json.dump(res, open(out, 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != 'local'}))
