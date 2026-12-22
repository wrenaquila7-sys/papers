import sys, os, json, time, zipfile, struct, ast
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
import importlib.util
_sp = importlib.util.spec_from_file_location('replay32', os.path.join(HERE, 'replay32.py'))
_argv = sys.argv
sys.argv = ['replay32']
R32 = importlib.util.module_from_spec(_sp)
_sp.loader.exec_module(R32)
sys.argv = _argv

def raw_arrays(path, names):
    out = {}
    with zipfile.ZipFile(path) as z:
        for nm in names:
            raw = z.read(nm + '.npy')
            assert raw[:6] == b'\x93NUMPY'
            if raw[6] == 1:
                hl = struct.unpack('<H', raw[8:10])[0]
                off = 10
            else:
                hl = struct.unpack('<I', raw[8:12])[0]
                off = 12
            hdr = ast.literal_eval(raw[off:off + hl].decode('latin1'))
            assert not hdr['fortran_order']
            out[nm] = (hdr['descr'], hdr['shape'], raw[off + hl:])
    return out

def main():
    k = int(sys.argv[1])
    CH = int(sys.argv[sys.argv.index('--chunk') + 1]) if '--chunk' in sys.argv else 20000
    T = int(sys.argv[sys.argv.index('--stride') + 1]) if '--stride' in sys.argv else 1
    t = int(sys.argv[sys.argv.index('--offset') + 1]) if '--offset' in sys.argv else 0
    path = os.path.join(HERE, 'boxes', 'bb_k%d.npz' % k)
    A = raw_arrays(path, ['lo', 'hi', 'flag'])
    assert A['lo'][0] == '<f8' and A['hi'][0] == '<f8' and (A['flag'][0] == '|u1')
    n = A['lo'][1][0]
    lob, hib, flb = (A['lo'][2], A['hi'][2], A['flag'][2])
    idx1 = [i for i in range(n) if flb[i] == 1]
    spec = R32.load('f32', 'k%d' % k, HERE)
    RMAXI = R32.PI * 451 / 1800
    outdir = os.path.join(HERE, 'full', 'k%d' % k)
    os.makedirs(outdir, exist_ok=True)
    nch = (len(idx1) + CH - 1) // CH
    print('replay_full k=%d: %d flag-1 boxes, %d chunks of %d; this run takes chunks c %% %d == %d | %s' % (k, len(idx1), nch, CH, T, t, time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())), flush=True)
    for c in range(nch):
        if c % T != t:
            continue
        fn = os.path.join(outdir, 'c%05d.json' % c)
        if os.path.exists(fn):
            continue
        t0 = time.time()
        worst = None
        refined = 0
        failed = []
        worst_box = None
        part = idx1[c * CH:(c + 1) * CH]
        for i in part:
            lo = [Fraction(v) for v in struct.unpack_from('<3d', lob, 24 * i)]
            hi = [Fraction(v) for v in struct.unpack_from('<3d', hib, 24 * i)]
            stack = [(lo, hi, 0)]
            while stack:
                l_, h_, dep = stack.pop()
                lb = R32.lower_bound(spec, l_, h_, RMAXI)
                if lb is not None and lb > 0:
                    if worst is None or lb < worst:
                        worst, worst_box = (lb, i)
                    continue
                if dep >= 8:
                    failed.append([i, [float(v) for v in l_], [float(v) for v in h_], None if lb is None else float(lb)])
                    continue
                refined += 1
                kk = max(range(3), key=lambda q: (h_[q] - l_[q]) / (Fraction(1, 64) if q == 0 else Fraction(1, 32)))
                m = (l_[kk] + h_[kk]) / 2
                a_ = list(h_)
                a_[kk] = m
                b_ = list(l_)
                b_[kk] = m
                stack += [(l_, a_, dep + 1), (b_, h_, dep + 1)]
        res = dict(k=k, chunk=c, first_index=part[0], last_index=part[-1], boxes=len(part), all_positive=len(failed) == 0, refinements=refined, failures=len(failed), failed_boxes=failed[:50], min_replay_lb=float(worst) if worst is not None else None, min_lb_box=worst_box, seconds=round(time.time() - t0, 1), finished=time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime()))
        tmp = fn + '.tmp'
        with open(tmp, 'w') as fh:
            json.dump(res, fh)
        os.replace(tmp, fn)
        with open(os.path.join(HERE, 'full', 'progress.jsonl'), 'a') as fh:
            fh.write(json.dumps({x: res[x] for x in res if x != 'failed_boxes'}) + '\n')
        print('  chunk %d/%d: %d boxes, failures %d, refinements %d, min lb %.3e, %.0f s (%.1f ms/box)' % (c, nch, len(part), len(failed), refined, res['min_replay_lb'] or float('nan'), res['seconds'], 1000 * res['seconds'] / max(1, len(part))), flush=True)
    print('replay_full k=%d: run finished %s' % (k, time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())), flush=True)
if __name__ == '__main__':
    main()
