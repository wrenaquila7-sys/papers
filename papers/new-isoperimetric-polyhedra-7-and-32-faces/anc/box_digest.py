import sys, hashlib
import numpy as np
for path in sys.argv[1:]:
    d = np.load(path, allow_pickle=False)
    flag = d['flag']
    h = hashlib.sha256()
    for key in ('lo', 'hi', 'flag'):
        h.update(np.ascontiguousarray(d[key]).tobytes())
    counts = [int((flag == v).sum()) for v in (1, 2, 0)]
    print('%s  positive_bound=%d inside_N=%d beyond_cutoff=%d  boxes_sha256=%s  file_sha256=%s' % (
        path.split('/')[-1], counts[0], counts[1], counts[2], h.hexdigest(), hashlib.sha256(open(path, 'rb').read()).hexdigest()))
