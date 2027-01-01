"""Exhaustive verification for the projection with at least one
four-colour tetrahedron. Only Python integers enter the comparisons.
"""
from functools import cache
from itertools import combinations, permutations, product
from math import lcm
import sys

from lengths import propose

if not __debug__:
    raise RuntimeError('Assertions must be on')

# A label is a single bit. A block of four bits is one colour pair.
# The blocks in reverse order give their complementary pairs.
colors = range(4)
pairs = list(combinations(colors, 2))
pair = [15 << 4*i for i in range(6)]
at = [sum(b for b, p in zip(pair, pairs) if j in p) for j in colors]
options = [i for i in range(16) if i.bit_count() >= 2]
den = lcm(*range(1, 29))
counts = [0]*9


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


@cache
def orders(sizes):
    # Choose an anchor with three displacement vectors if possible.
    want = 3 if 3 in sizes else 4
    codes = []
    for p in permutations(range(4)):
        q = [pairs.index(tuple(sorted([p[i], p[j]]))) for i, j in pairs]
        if sizes[q[0]] == want:
            code = tuple(sizes[k] for k in q)
            order = [(k, 1 if p[i] < p[j] else -1) for k, (i, j) in zip(q, pairs)]
            codes.append((code, order))
    smallest = min(c for c, o in codes)
    return [o for c, o in codes if c == smallest]


def encodings(G):
    # Put two differences of an ordered triple on the coordinate axes.
    # The shift z makes the first offset of every pair 0j vanish.
    # bytes() checks the range of each biased coordinate without wrapping.
    for order in orders(tuple(map(len, G))):
        g = [[(s*x, s*y) for x, y in G[k]] for k, s in order]
        for p, q, r in permutations(g[0], 3):
            a, b = sub(q, p)
            c, d = sub(r, p)
            sign = a*d-b*c
            assert abs(sign) == 1
            z = [(0, 0)]
            code = []
            for (i, j), block in zip(pairs, g):
                pts = sorted((sign*(d*x-c*y), sign*(a*y-b*x)) for x, y in block)
                if i == 0:
                    z.append(pts[0])
                dx, dy = sub(z[i], z[j])
                code.append(len(pts))
                for x, y in pts:
                    code.extend((80+dx+x, 80+dy+y))
            yield bytes(code)


def windows():
    for o in permutations((1, 2, 3)):
        cycle = (0,)+o
        # Label a circle interval by the set of starting vertices of its gaps.
        arcs = []
        for i, j in pairs:
            a, b = cycle.index(i), cycle.index(j)
            arcs.append(frozenset((cycle+cycle)[a:b+4*(b < a)]))
        for mask in range(64):
            flag = tuple((mask >> i) & 1 for i in range(6))
            short = [a for a, b in zip(arcs, flag) if b]
            long = [a for a, b in zip(arcs, flag) if not b]
            if any(a <= b for a in long for b in short):
                continue
            if any(len(a | b) == 4 for a, b in combinations(short, 2)):
                continue
            G = []
            for (i, j), b in zip(pairs, flag):
                d = int(cycle.index(i) > cycle.index(j))
                G.append([(d, 0), (d-1, 0), (d+b, -1), (d+b-1, -1)])
            yield G


def check(G, targets):
    # Precompute incidences for each of the four triples separately.
    V = [v for group in G for v in group]
    T = []
    for i, j, k in combinations(range(4), 3):
        ids = [pairs.index(p) for p in [(i, j), (i, k), (j, k)]]
        tri = []
        for x, y, z in product(*(range(4*i, 4*i+4) for i in ids)):
            if sub(V[y], V[x]) == V[z]:
                tri.append((1 << x)+(1 << y)+(1 << z))
        table = {}
        for q in product(options, repeat=3):
            mask = sum(a << (4*b) for a, b in zip(q, ids))
            seen = repeat = 0
            for t in tri:
                if (mask & t) == t:
                    repeat |= t & seen
                    seen |= t
            table[q] = seen, repeat
        T.append(table)
    quads = []
    for a, b, c, d, e, f in product(range(4), repeat=6):
        if (sub(G[1][b], G[0][a]) == G[3][d]
                and sub(G[2][c], G[0][a]) == G[4][e] and sub(G[2][c], G[1][b]) == G[5][f]):
            quads.append(sum(1 << (4*k+u) for k, u in enumerate([a, b, c, d, e, f])))
    count = raw = 0
    for a, b, c, d, e, f in product(options, repeat=6):
        mask = a+(b << 4)+(c << 8)+(d << 12)+(e << 16)+(f << 20)
        if mask.bit_count() == 12:
            continue
        raw += 1
        x0, y0 = T[0][a, b, d]
        x1, y1 = T[1][a, c, e]
        x2, y2 = T[2][b, c, f]
        x3, y3 = T[3][d, e, f]
        # At least two projected triangles at every edge, allowing them to
        # come from different colour triples or the same one.
        twice = y0 | y1 | y2 | y3 | (x0 & x1) | (x2 & x3) | ((x0 | x1) & (x2 | x3))
        if twice != mask:
            continue
        forced = mask
        for q in quads:
            if q & mask == q:
                forced &= ~q
        if forced == mask:
            continue
        if any((forced & p).bit_count() > (2 if (mask & q).bit_count() == 2 else 1)
               for p, q in zip(pair, reversed(pair))):
            continue
        H = [[v for l, v in enumerate(V) if ((mask & p) >> l) & 1] for p in pair]
        if next(encodings(H)) not in targets:
            start(mask, V)
            check_graph()
            targets.update(encodings(H))
        count += 1
    assert raw == 11**6-6**6
    return count


def bits(n):
    while n:
        yield n & -n
        n &= n-1


def subsets(n):
    # All masks within n, by adjoining each new element in turn.
    result = [0]
    for b in bits(n):
        result += [a+b for a in result]
    return result


def inequality(weights, beta, cost, denominator=1, target=16384):
    # Assemble the sum with sites 0,1,2 free and site 3 pinned. Fraction-free
    # symmetric elimination gives the 3- and 5-row leading minors.
    mat = [[0]*5 for _ in range(5)]
    for w, x in zip(weights, rows, strict=True):
        for i, a in x:
            for j, b in x:
                if i >= j:
                    mat[i][j] += w*a*b
    prev = 1
    for i, col in enumerate(mat):
        pivot = col[i]
        assert pivot > 0
        if i == 2:
            site = pivot
        for j in range(i+1, 5):
            for k in range(i+1, j+1):
                num = pivot*mat[j][k]-mat[j][i]*mat[k][i]
                mat[j][k], rem = divmod(num, prev)
                assert rem == 0
        prev = pivot
    return 27*target*prev*beta-125*cost**3*site*denominator


def reject(reason):
    print('FAIL', reason)
    raise SystemExit(1)


def exclude(seam, two=0):
    # This is the only length-based rejection. It uses just the edge
    # classes in this call, regardless of how the weights were found.
    key = (seam, two)
    if key in cache_here:
        return cache_here[key]
    result = propose(labels, seam, two)
    if result is None:
        cache_here[key] = False
        return False
    weights, beta, cost = result
    assert (seam | two) & ~edges == 0
    assert beta > 0 and cost > 0 and min(weights) >= 0
    u = sum(w for e, w in zip(E, weights) if e & seam)
    v = sum(w for e, w in zip(E, weights) if e & (two & ~seam))
    # The length bound on this combination is base + 2*u*r - z*r^2.
    base = 4*sum(weights)-3*u-v+4*beta
    z = 4*beta-u-v
    if mode == 'control-cost' and z > u > 0:
        cost = max(base, base+2*u-z)
    if max(base, base+2*u-z) > cost:
        reject('cost at endpoint')
    if z > u and (cost-base)*z < u*u:
        reject('cost at interior maximum')
    if inequality(weights, beta, cost) <= 0:
        reject('length determinant')
    counts[1] += 1
    cache_here[key] = True
    return True


def cliques(cols):
    # Give each other column its displacement from the first.
    i = cols[0]
    for choice in product(*(bits(edges & at[i] & at[j]) for j in cols[1:])):
        h = sum(choice)
        for a, b in combinations(choice, 2):
            candidates = edges & at[other[i, a]] & at[other[i, b]]
            e = next((t for t in bits(candidates) if xy[t] == sub(xy[b], xy[a])), 0)
            if not e:
                break
            h |= e
        else:
            yield h


def has_cycle(s):
    a, *rest = bits(s)
    for order in permutations(rest):
        if all(x in adj[y] for x, y in zip((a,)+order, order+(a,))):
            return True
    return False


def link(i, mandatory):
    req = at[i] & mandatory
    out = []
    for s in subsets((edges & at[i]) ^ req):
        s |= req
        if s:
            if not 3 <= s.bit_count() <= 6 or any((s & p).bit_count() > 2 for p in pair):
                continue
            if not has_cycle(s):
                continue
        if not exclude(s | mandatory):
            out.append(s)
    return out


def wall_choices():
    options = []
    for p in range(6):
        block = edges & pair[p]
        required = forced & block
        if required.bit_count() > 2:
            return
        opp = list(bits(edges & pair[5-p]))
        if len(opp) != 2:
            if required.bit_count() == 2:
                return
            options.append([required])
        else:
            a, b = map(xy.get, opp)
            differences = (sub(a, b), sub(b, a))
            options.append([x+y for x, y in combinations(bits(block), 2)
                            if not (required & ~(x+y))
                            and sub(xy[x], xy[y]) in differences])
    for z in product(*options):
        if not exclude(sum(z)):
            yield sum(z)


def num_components(q, doubles):
    groups = [{i} for i in colors]
    for e in bits(q & ~doubles):
        i, j = endpoints[e]
        a, b = (next(g for g in groups if x in g) for x in (i, j))
        if a != b:
            groups.remove(b)
            a.update(b)
    return len(groups)


def face_vectors(caps, n):
    if not caps:
        if n == 0:
            yield ()
        return
    for x in range(max(0, n-sum(caps[1:])), min(n, caps[0])+1):
        for y in face_vectors(caps[1:], n-x):
            yield (x,)+y


def terminal(stars, ds, n, repeat, face_caps, targets):
    # Each list has one vector for each missing colour. Build N_e
    # and the incidence lower bound on each doubled edge from scratch.
    vectors = [tuple(face_vectors(c, t)) for c, t in zip(face_caps, targets)]
    for groups in product(*vectors):
        counts[6] += 1
        occ = {e: 2*sum(bool(s & e) for s in stars) for e in E}
        bound = {e: occ[e]//2 for e in bits(ds)}
        for group, fs in zip(groups, tri):
            for k, t in zip(group, fs):
                if k:
                    for e in bits(t):
                        occ[e] += k
                    if k == 3 or (k == 2 and (t & ds).bit_count() == 2):
                        for e in bits(t & ds):
                            bound[e] += 1
        assert sum(occ.values())+repeat == 6*n
        if min(occ.values()) < 3:
            continue
        beta = den*repeat
        for e, a in bound.items():
            a = max(3, a)
            b = occ[e]-a
            if b < a:
                break
            assert a+b <= 28 and den % (a+b) == 0
            beta += den*a*b//(a+b)
        else:
            counts[7] += 1
            target = 16383 if mode == 'control-target' else 16384
            weights = [occ[e] for e in E]
            margin = inequality(weights, beta, 16*n, den, target)
            if margin < 0:
                reject(f'face determinant at {edges} {ds}')
            if margin == 0:
                assert all(occ[e] == 2*max(3, a) for e, a in bound.items())
                assert beta % den == 0
                print('tight', edges, ds, 'T', n, 's', repeat, 'beta', beta//den, flush=True)
                counts[8] += 1


def lifts(stars):
    # Compute the induced edge minus triangle count in each pair directly.
    counts[2] += 1
    required = stars[0] | stars[1] | stars[2] | stars[3]
    repeat = sum(map(int.bit_count, stars))
    vertical = sum(map(bool, stars))

    def by_value(p):
        # List all subsets in one block, grouped by b_ij minus t_ij.
        i, j = pairs[p]
        b = edges & pair[p]
        c = (b.bit_count()+bool(stars[i])+bool(stars[j])
             -(b & stars[i]).bit_count()-(b & stars[j]).bit_count())
        out = {}
        for e in subsets(b & ~required):
            d = e | (b & required)
            out.setdefault(c+d.bit_count(), []).append(d)
        return out

    choices = []
    for p in range(3):
        a, b = by_value(p), by_value(5-p)
        choices.append([e | f for k in a.keys() & b.keys() for e in a[k] for f in b[k]])
    base_n = edges.bit_count()+vertical-4
    extra = [sum(s.bit_count()-2*(s & at[j]).bit_count() for i, s in enumerate(stars) if i != j)
             for j in colors]
    seam_cap = {t: sum((t & s).bit_count() == 2 for s in stars) for fs in tri for t in fs}
    for x, y, z in product(*choices):
        ds = x | y | z
        n = base_n+ds.bit_count()
        if n < 23 or n <= repeat:
            continue
        if (n-repeat) % 2:
            continue
        counts[3] += 1
        half = (n-repeat)//2
        targets = [half+u for u in extra]
        # Try the first bound of (21) before computing the second.
        if any(sum(max(1, (f & ds).bit_count()) for f in fs) < k
               for fs, k in zip(tri, targets)):
            continue
        qc = {q: num_components(q, ds) for q in quad}
        caps = [[min(max(1, (f & ds).bit_count()),
                     seam_cap[f]+sum(qc[q] for q in containing[f])//2)
                 for f in fs] for fs in tri]
        if any(sum(c) < k for c, k in zip(caps, targets)):
            continue
        counts[4] += 1
        if exclude(required, ds):
            continue
        counts[5] += 1
        terminal(stars, ds, n, repeat, caps, targets)


def check_graph():
    global tri, quad, adj, forced, containing
    counts[0] += 1
    tri = [list(cliques([i for i in colors if i != j])) for j in colors]
    quad = list(cliques(list(colors)))
    adj = {e: set() for e in E}
    containing = {}
    for fs in tri:
        for f in fs:
            containing[f] = [q for q in quad if f & q == f]
            for a, b in permutations(bits(f), 2):
                adj[a].add(b)
    assert quad and min(map(len, adj.values())) >= 4
    forced = edges
    for q in quad:
        forced &= ~q
    for req in wall_choices():
        choices = [link(i, req) for i in colors]
        for stars in product(*choices):
            if any(((stars[i] & stars[j]).bit_count() == 2) !=
                   ((edges & pair[5-p]).bit_count() == 2) for p, (i, j) in enumerate(pairs)):
                continue
            seam = req
            for s in stars:
                seam |= s
                if exclude(seam):
                    break
            else:
                lifts(stars)


def start(mask, offsets):
    global edges, E, xy, rows, endpoints, other, labels, cache_here
    # Reset all data and all cached decisions specific to this graph.
    edges = mask
    E = list(bits(edges))
    xy = {e: offsets[e.bit_length()-1] for e in E}
    endpoints = {e: pairs[(e.bit_length()-1)//4] for e in E}
    other = {}
    rows = []
    labels = []
    for e, (i, j) in endpoints.items():
        other[i, e], other[j, e] = j, i
        row = tuple(int(j == k)-int(i == k) for k in range(3))+xy[e]
        rows.append([(k, v) for k, v in enumerate(row) if v])
        labels.append((e, i, j, *xy[e]))
    cache_here = {}


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'full'
    assert mode in ('full', 'control-cost', 'control-target') and len(sys.argv) <= 2
    targets = set()
    hits = []
    for window in windows():
        hits.append(check(window, targets))
        if len(hits) == 1 or len(hits)%10 == 0:
            print('windows', len(hits), 'graphs', counts[0], 'certificates', counts[1], flush=True)
    print('windows, subsets, passing initial tests')
    print(len(hits), len(hits)*(11**6-6**6), sum(hits))
    print('graphs, certificates, stars, lift choices, feasible, unpruned, lists, tests, tight')
    print(*counts)
    assert len(hits) == 65 and sum(hits) == 740947
    assert counts == [4329, 30067, 3167, 902191, 48649, 2781, 759648, 606650, 3]
    assert mode == 'full'
    print('Columns PASS')
