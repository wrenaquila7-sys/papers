import os, json, glob
HERE = os.path.dirname(os.path.abspath(__file__))
FLAG1 = {0: 2314449, 1: 3058986, 2: 1877901, 3: 2630908}
CH = 20000
tot_b = tot_s = 0
for k in (1, 0, 2, 3):
    fs = sorted(glob.glob(os.path.join(HERE, 'full', 'k%d' % k, 'c*.json')))
    R = [json.load(open(f)) for f in fs]
    nb = sum((r['boxes'] for r in R))
    nf = sum((r['failures'] for r in R))
    sec = sum((r['seconds'] for r in R))
    mlb = min([r['min_replay_lb'] for r in R if r['min_replay_lb'] is not None] or [float('nan')])
    nch = (FLAG1[k] + CH - 1) // CH
    tot_b += nb
    tot_s += sec
    print('k=%d: chunks %d / %d, boxes %d / %d (%.1f %%), failures %d, refinements %d, min replay lb %.3e, %.1f h of compute%s' % (k, len(R), nch, nb, FLAG1[k], 100.0 * nb / FLAG1[k], nf, sum((r['refinements'] for r in R)), mlb, sec / 3600, '' if nf == 0 else '  FAILED chunks: %s' % [r['chunk'] for r in R if r['failures']]))
if tot_b:
    rate = tot_s / tot_b
    rem = sum(FLAG1.values()) - tot_b
    print('overall: %d of %d boxes, %.1f ms/box, remaining about %.1f h on one thread' % (tot_b, sum(FLAG1.values()), 1000 * rate, rem * rate / 3600))
