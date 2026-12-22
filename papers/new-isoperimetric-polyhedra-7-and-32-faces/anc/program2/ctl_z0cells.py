"""ctl_z0cells.py -- positive control at the exact zero: every cell CONTAINING z0 (at depths 6..40 of the dyadic grid) must be refused by
BB.evaluate (flag 0), for the bipyramid and for f32 k = 1 without N; their neighbours at the same depth are reported for contrast."""
import json
from flint import arb, ctx
import ivcore as C
import load_certs as L
import load_certs32 as L32
from bb_run import BB, A


def z0_from_angles(A, B, Cc):
    """same map as z0_from_angles (copied: local_t0 runs its main code at import)"""
    S = (A + B + Cc) / 2
    cot2 = (S - A).cos() * (S - B).cos() * (S - Cc).cos() / (-(S.cos()))
    R = (1 / cot2.sqrt()).atan()
    ys = []
    for al in (A, B, Cc):
        beta = S - al
        h = (1 / (R.cos() * beta.tan())).atan()
        ys.append(h / C.pi())
    return R, ys

out = {}
for which in ('bip', 'f32'):
    ctx.prec = 256
    if which == 'bip':
        R0, ys = z0_from_angles(2 * C.pi() / 5, C.pi() / 2, C.pi() / 2)
    else:
        R0, ys = z0_from_angles(2 * C.pi() / 5, C.pi() / 3, C.pi() / 3)
    ctx.prec = 64
    if which == 'bip':
        ineq = L.load_bip()[0]; rmax = arb(747) * C.pi() / 1800
    else:
        ineq, rmax = L32.load_type(1, 'R0')
    bb = BB(ineq, rmax, N=None)
    z = [float(R0.mid()), float(ys[0].mid()), float(ys[1].mid())]
    res = []
    for depth in range(6, 41, 2):
        lR = depth; ly = depth
        iR = int(z[0] / float(bb.Rtop) * 2 ** lR); a = int(z[1] * 2 ** ly); b = int(z[2] * 2 ** ly)
        cell = (iR, lR, a, b, ly, 0)
        flag, lb, D = bb.evaluate(cell)
        # neighbour one cell away in R
        flag2, lb2, _ = bb.evaluate((iR + 2, lR, a, b, ly, 0))
        res.append({'depth': depth, 'flag_z0cell': flag, 'lb_z0cell': float(lb), 'flag_neighbour+2R': flag2, 'lb_neighbour': float(lb2)})
    out[which] = {'all_z0_cells_refused': all(r['flag_z0cell'] == 0 for r in res), 'detail': res}
print(json.dumps(out, indent=0))
