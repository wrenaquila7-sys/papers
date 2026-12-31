"""run_one.py -- run the branch and bound for one inequality and save leaves + summary.
usage: run_one.py <which> <outprefix> [maxeval] [Nbox.json]
  which = bip | g<G>t<T> (f7 graphs, from exact_g<G>.json) | f32k<K>[_<rmax tag>]  (f32 types, see load_certs32)
"""
import sys, json, time, os
from flint import arb
import ivcore as C
import load_certs as L
from bb_run import BB

which = sys.argv[1]
out = sys.argv[2]
maxeval = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3] != '0' else None
nbox = sys.argv[4] if len(sys.argv) > 4 else None

N = None
if nbox:
    nb = json.load(open(nbox))
    nb = nb.get('N', nb)   # accepts the output file of local_t0.py or a file holding only its 'N' entry
    # exact dyadic bounds given as [num, shift]
    N = {k: (arb(nb[k][0][0]) / arb(2) ** nb[k][0][1], arb(nb[k][1][0]) / arb(2) ** nb[k][1][1]) for k in ('R', 'y0', 'y1')}

if which == 'bip':
    ineq, _, _ = L.load_bip()
    rmax = arb(747) * C.pi() / 1800
elif which.startswith('g'):
    g = int(which[1]); t = int(which.split('t')[1])
    ineqs, _, _ = L.load_graph(g)
    ineq = ineqs[t]
    rmax = arb(747) * C.pi() / 1800
elif which.startswith('f32k'):
    import load_certs32 as L32
    k = int(which[4])
    tag = which.split('_')[1] if '_' in which else 'R0'
    ineq, rmax = L32.load_type(k, tag)
else:
    raise SystemExit('unknown ' + which)

logf = open(out + '.log', 'a')
print('start %s %s maxeval=%s N=%s' % (which, time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime()), maxeval, nbox), file=logf, flush=True)
bb = BB(ineq, rmax, N=N, maxeval=maxeval, log=logf, tag=which)
bb.run()
ok, tot = bb.volume_check()
flags = {}
for l in bb.leaves:
    flags[l[6]] = flags.get(l[6], 0) + 1
summ = {'which': which, 'leaves': len(bb.leaves), 'flags': {str(k): v for k, v in flags.items()}, 'fails': len(bb.fail),
        'evals': bb.neval, 'points': bb.npoint, 'seconds': round(bb.seconds, 1), 'min_lb_proved': bb.minlb,
        'volume_ok': ok, 'volume': str(tot), 'Rtop_num': bb.Rtop_num, 'finished_utc': time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime()),
        'N': nbox, 'fail_cells': bb.fail[:50]}
json.dump(summ, open(out + '.json', 'w'), indent=1)
bb.save(out + '.npz')
print(json.dumps(summ), file=logf, flush=True)
print(json.dumps({k: v for k, v in summ.items() if k != 'fail_cells'}))
