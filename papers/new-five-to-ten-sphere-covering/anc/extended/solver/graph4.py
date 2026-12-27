"""Exact combinatorics of E[W^4 w] for W = (1/2) xi^T Y xi, Y symmetric with zero diagonal and entry sum 0, w symmetric in xi.

W^4 = 2^-4 sum over I : {0..7} -> {1..n} of prod_a Y(I(2a), I(2a+1)) prod_s xi_{I(s)}.  Group the maps I by their kernel, a
set partition pi of the 8 slots: E[prod xi_{I(s)} w] = m(pi) depends only on the block sizes.  With inj_pi the sum over maps
with kernel exactly pi and hom_tau the sum over maps constant on the blocks of tau, Moebius inversion on the partition lattice
gives inj_pi = sum_{tau >= pi} mu(pi, tau) hom_tau, mu(pi, tau) = prod_{B in tau} (-1)^(b-1) (b-1)!, b = number of blocks of pi
inside B.  So E[W^4 w] = 2^-4 sum_tau kappa_tau hom_tau(Y), kappa_tau = sum_{pi <= tau} mu(pi, tau) m(pi), and kappa_tau depends
only on the block sizes of tau.  hom_tau(Y) is the homomorphism sum of the multigraph with the blocks of tau as vertices and the
four slot pairs as edges.  It is 0 if there is a loop, or a component that is one simple edge."""
from fractions import Fraction as F
from itertools import permutations
import math


def set_partitions(m):
    """restricted growth strings of length m"""
    def rec(pre, k):
        if len(pre) == m:
            yield tuple(pre)
            return
        for c in range(k + 1):
            yield from rec(pre + [c], max(k, c + 1))
    yield from rec([], 0)


def canon(edges, nv):
    """canonical form of a multigraph on nv vertices (edges with repetition), by brute force over vertex orders that keep the degree order"""
    deg = [0] * nv
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    order = sorted(range(nv), key=lambda x: -deg[x])
    groups = {}
    for x in order:
        groups.setdefault(deg[x], []).append(x)
    keys = sorted(groups, reverse=True)
    best = None

    def rec(i, assign, nxt):
        nonlocal best
        if i == len(keys):
            e = tuple(sorted(tuple(sorted((assign[u], assign[v]))) for u, v in edges))
            if best is None or e < best:
                best = e
            return
        g = groups[keys[i]]
        for p in permutations(g):
            a = dict(assign)
            for j, x in enumerate(p):
                a[x] = nxt + j
            rec(i + 1, a, nxt + len(g))
    rec(0, {}, 0)
    return best, tuple(sorted(deg, reverse=True))


def single_edge_component(edges, nv):
    deg = [0] * nv
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return any(deg[u] == 1 and deg[v] == 1 for u, v in edges)


def types(k=4):
    """{canonical edge list: (count of set partitions, degree sequence)} for the types that do not vanish"""
    out = {}
    for rg in set_partitions(2 * k):
        nv = max(rg) + 1
        edges = [(rg[2 * a], rg[2 * a + 1]) for a in range(k)]
        if any(u == v for u, v in edges) or single_edge_component(edges, nv):
            continue
        key, deg = canon(edges, nv)
        c, d = out.get(key, (0, deg))
        assert d == deg
        out[key] = (c + 1, deg)
    return out


def _splits(b):
    """{sorted sub-block sizes: sum of mu over the set partitions of a b-set with these sizes}"""
    out = {}
    for rg in set_partitions(b):
        r = max(rg) + 1
        sizes = tuple(sorted((rg.count(c) for c in range(r)), reverse=True))
        out[sizes] = out.get(sizes, 0) + (-1) ** (r - 1) * math.factorial(r - 1)
    return out


_SPL = {}


def kappa_form(deg):
    """kappa for block sizes deg as an integer linear form {pattern: coefficient}"""
    cur = {(): 1}
    for b in deg:
        if b not in _SPL:
            _SPL[b] = _splits(b)
        new = {}
        for p, c in cur.items():
            for q, d in _SPL[b].items():
                r = tuple(sorted(p + q, reverse=True))
                new[r] = new.get(r, 0) + c * d
        cur = new
    return {p: c for p, c in cur.items() if c}


# names of the 15 quartic types, by canonical edge list; filled and checked by name_types()
def hom_sum(edges, nv, Y):
    """brute force homomorphism sum (exact for integer Y)"""
    n = len(Y)
    adj = [[] for _ in range(nv)]
    for u, v in edges:
        adj[max(u, v)].append(min(u, v))

    def rec(i, a, val):
        if i == nv:
            return val
        s = 0
        for x in range(n):
            w = val
            for u in adj[i]:
                w *= Y[a[u]][x]
                if not w:
                    break
            if w:
                s += rec(i + 1, a + [x], w)
        return s
    return rec(0, [], 1)


NAMES = {
    ((0, 1),) * 4: 'K2^4',
    ((0, 1), (0, 1), (0, 1), (0, 2)): 'P3(3,1)',
    ((0, 1), (0, 1), (0, 2), (0, 2)): 'P3(2,2)',
    ((0, 1), (0, 1), (0, 2), (1, 2)): 'K3(2,1,1)',
    ((0, 1), (0, 1), (0, 2), (0, 3)): 'K13(2,1,1)',
    ((0, 1), (0, 2), (0, 3), (0, 4)): 'K14',
    ((0, 1), (0, 1), (0, 2), (1, 3)): 'P4(1,2,1)',
}


def closed_form(name, Y):
    """the closed formulas used for the ranges, exact for integer Y (used to identify and test the types)"""
    n = len(Y)
    R = range(n)
    r = [sum(Y[i]) for i in R]
    d = [sum(x * x for x in Y[i]) for i in R]
    Y2 = [[sum(Y[i][k] * Y[k][j] for k in R) for j in R] for i in R]
    Yr = [sum(Y[i][j] * r[j] for j in R) for i in R]
    if name == 'K2^4':
        return sum(Y[i][j] ** 4 for i in R for j in R)
    if name == 'P3(3,1)':
        return sum(Y[i][j] ** 3 * r[j] for i in R for j in R)
    if name == 'P3(2,2)':
        return sum(x * x for x in d)
    if name == 'K3(2,1,1)':
        return sum(Y[i][j] ** 2 * Y2[i][j] for i in R for j in R)
    if name == 'P4(2,1,1)':
        return sum(d[j] * Yr[j] for j in R)
    if name == 'P4(1,2,1)':
        return sum(Y[i][j] ** 2 * r[i] * r[j] for i in R for j in R)
    if name == 'K13(2,1,1)':
        return sum(d[j] * r[j] ** 2 for j in R)
    if name == 'C4':
        return sum(Y2[i][j] ** 2 for i in R for j in R)
    if name == 'paw':
        return sum(Y2[i][j] * Y[i][j] * r[i] for i in R for j in R)
    if name == 'P5':
        return sum(x * x for x in Yr)
    if name == 'K14':
        return sum(x ** 4 for x in r)
    if name == 'fork':
        return sum(r[j] ** 2 * Yr[j] for j in R)
    if name == '2K2^2':
        return sum(d) ** 2
    if name == 'K2^2+P3':
        return sum(d) * sum(x * x for x in r)
    if name == '2P3':
        return sum(x * x for x in r) ** 2
    raise KeyError(name)


ALL = ['K2^4', 'P3(3,1)', 'P3(2,2)', 'K3(2,1,1)', 'P4(2,1,1)', 'P4(1,2,1)', 'K13(2,1,1)', 'C4', 'paw', 'P5', 'K14', 'fork', '2K2^2', 'K2^2+P3', '2P3']
DEG = {'K2^4': (4, 4), 'P3(3,1)': (4, 3, 1), 'P3(2,2)': (4, 2, 2), 'K3(2,1,1)': (3, 3, 2), 'P4(2,1,1)': (3, 2, 2, 1), 'P4(1,2,1)': (3, 3, 1, 1),
       'K13(2,1,1)': (4, 2, 1, 1), 'C4': (2, 2, 2, 2), 'paw': (3, 2, 2, 1), 'P5': (2, 2, 2, 1, 1), 'K14': (4, 1, 1, 1, 1), 'fork': (3, 2, 1, 1, 1),
       '2K2^2': (2, 2, 2, 2), 'K2^2+P3': (2, 2, 2, 1, 1), '2P3': (2, 2, 1, 1, 1, 1)}


def random_Y(n, rnd, m=3, zero_sum=True):
    Y = [[0] * n for _ in range(n)]
    prs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for i, j in prs:
        Y[i][j] = Y[j][i] = rnd.randint(-m, m)
    if zero_sum:
        t = sum(Y[i][j] for i, j in prs)
        while t:
            i, j = prs[rnd.randrange(len(prs))]
            s = 1 if t > 0 else -1
            Y[i][j] -= s
            Y[j][i] = Y[i][j]
            t -= s
    return Y


def name_types():
    """identify each enumerated type with one closed formula by exact evaluation on random integer matrices"""
    import random
    rnd = random.Random(5)
    T = types(4)
    assert len(T) == 15
    Ys = [random_Y(5, rnd) for _ in range(4)]
    res = {}
    for key, (cnt, deg) in T.items():
        nv = max(max(e) for e in key) + 1
        vals = [hom_sum(key, nv, Y) for Y in Ys]
        hits = [nm for nm in ALL if DEG[nm] == deg and [closed_form(nm, Y) for Y in Ys] == vals]
        assert len(hits) == 1, (key, deg, hits)
        res[hits[0]] = (cnt, deg, key)
    assert sorted(res) == sorted(ALL)
    return res


# number of set partitions of the 8 slots giving each type (checked against the enumeration by self_test)
COUNT = {'K2^4': 8, 'P3(3,1)': 64, 'P3(2,2)': 48, 'K3(2,1,1)': 96, 'P4(2,1,1)': 192, 'P4(1,2,1)': 96, 'K13(2,1,1)': 96, 'C4': 48, 'paw': 192, 'P5': 192,
         'K14': 16, 'fork': 192, '2K2^2': 12, 'K2^2+P3': 48, '2P3': 48}
DEGS = sorted(set(DEG.values()), reverse=True)
KAPPA = {d: kappa_form(d) for d in DEGS}
PATS8 = sorted({p for f in KAPPA.values() for p in f}, reverse=True)


def self_test(log=print):
    import random
    from itertools import product
    T = name_types()
    for nm in ALL:
        assert T[nm][0] == COUNT[nm] and T[nm][1] == DEG[nm], nm
    # the identity E[W^4 w] = 2^-4 sum N kappa hom, for an arbitrary integer "moment function" of the pattern, exactly
    rnd = random.Random(11)
    pats = sorted({tuple(sorted((rg.count(c) for c in range(max(rg) + 1)), reverse=True)) for rg in set_partitions(8)}, reverse=True)
    ok = True
    for n in (4, 5):
        Y = random_Y(n, rnd, 2)
        m = {p: rnd.randint(-50, 50) for p in pats}
        lhs = 0
        for I in product(range(n), repeat=8):
            w = Y[I[0]][I[1]] * Y[I[2]][I[3]] * Y[I[4]][I[5]] * Y[I[6]][I[7]]
            if w:
                cnt = {}
                for x in I:
                    cnt[x] = cnt.get(x, 0) + 1
                lhs += w * m[tuple(sorted(cnt.values(), reverse=True))]
        rhs = sum(COUNT[nm] * sum(c * m[p] for p, c in KAPPA[DEG[nm]].items()) * closed_form(nm, Y) for nm in ALL)
        assert lhs == rhs, (n, lhs, rhs)
        # control: with entry sum != 0 the single-edge types do not vanish and the two sides must differ
        Yb = [row[:] for row in Y]
        Yb[0][1] += 1
        Yb[1][0] += 1
        lhs = 0
        for I in product(range(n), repeat=8):
            w = Yb[I[0]][I[1]] * Yb[I[2]][I[3]] * Yb[I[4]][I[5]] * Yb[I[6]][I[7]]
            if w:
                cnt = {}
                for x in I:
                    cnt[x] = cnt.get(x, 0) + 1
                lhs += w * m[tuple(sorted(cnt.values(), reverse=True))]
        rhs = sum(COUNT[nm] * sum(c * m[p] for p, c in KAPPA[DEG[nm]].items()) * closed_form(nm, Yb) for nm in ALL)
        assert lhs != rhs
    log('   graph sums: 15 types, counts and closed formulas identified; expansion exact in integers for n = 4, 5; control with entry sum != 0 differs')


if __name__ == '__main__':
    import time
    t = time.time()
    self_test()
    print('%d patterns of degree 8, %.1f s' % (len(PATS8), time.time() - t))
    for nm in ALL:
        print(nm, COUNT[nm], DEG[nm], {k: v for k, v in KAPPA[DEG[nm]].items()})
