# combi.py - exact combinatorial data (integers and rationals only), computed from the definitions.
#   graph_table():   the types of loopless multigraphs with 4 edges and no single-edge component: multiplicity N, degree sequence,
#                    and kappa as an integer combination of moment patterns (Moebius inversion on the lattice of set partitions)
#   pair_forms(n):   E|P_A B|^2 and E|P_A B|^4 (A = E, L) as rational combinations of moment patterns
#   cubic_gram(n):   the matrices Gamma^(k) with |T_k|^2 = sum_{p,q} t_p t_q Gamma^(k)_{pq}, T = sum_p t_p 1_p
import itertools, math
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from core import PAT4, PAT6, PAT8


def set_partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def canon(edges, v):
    """canonical form of a multigraph on vertices 0..v-1 (brute force over permutations)"""
    best = None
    for perm in itertools.permutations(range(v)):
        e = tuple(sorted(tuple(sorted((perm[a], perm[b]))) for a, b in edges))
        if best is None or e < best:
            best = e
    return best


NAMED = {
    'K2^4': [(0, 1)] * 4,
    'P3(3,1)': [(0, 1)] * 3 + [(0, 2)],
    'P3(2,2)': [(0, 1)] * 2 + [(0, 2)] * 2,
    'K3(2,1,1)': [(0, 1)] * 2 + [(1, 2), (0, 2)],
    'P4(2,1,1)': [(0, 1)] * 2 + [(1, 2), (2, 3)],
    'P4(1,2,1)': [(0, 1), (1, 2), (1, 2), (2, 3)],
    'K13(2,1,1)': [(0, 1)] * 2 + [(0, 2), (0, 3)],
    'C4': [(0, 1), (1, 2), (2, 3), (3, 0)],
    'paw': [(0, 1), (1, 2), (2, 0), (0, 3)],
    'P5': [(0, 1), (1, 2), (2, 3), (3, 4)],
    'K14': [(0, 1), (0, 2), (0, 3), (0, 4)],
    'fork': [(0, 1), (0, 2), (0, 3), (3, 4)],
    'K2^2+K2^2': [(0, 1)] * 2 + [(2, 3)] * 2,
    'K2^2+P3': [(0, 1)] * 2 + [(2, 3), (3, 4)],
    'P3+P3': [(0, 1), (1, 2), (3, 4), (4, 5)],
}
ORDER = list(NAMED)


def nverts(edges):
    return 1 + max(max(e) for e in edges)


def components(edges, v):
    par = list(range(v))

    def f(x):
        while par[x] != x:
            x = par[x]
        return x
    for a, b in edges:
        par[f(a)] = f(b)
    comp = defaultdict(list)
    for e in edges:
        comp[f(e[0])].append(e)
    return list(comp.values())


def kappa_of_blocks(sizes):
    """kappa for a set partition whose blocks have the given sizes: sum over refinements, as {pattern: integer}"""
    # refinements of one block of size d: number of set partitions with the given block sizes times (-1)^(b-1)(b-1)!
    out = Counter({(): 1})
    for d in sizes:
        one = Counter()
        for p in set_partitions(range(d)):
            b = len(p)
            one[tuple(sorted((len(x) for x in p), reverse=True))] += (-1) ** (b - 1) * math.factorial(b - 1)
        new = Counter()
        for k1, c1 in out.items():
            for k2, c2 in one.items():
                new[tuple(sorted(k1 + k2, reverse=True))] += c1 * c2
        out = new
    return {k: c for k, c in out.items() if c}


def graph_table(k=4):
    canon_named = {canon(e, nverts(e)): name for name, e in NAMED.items()}
    count = Counter()
    skipped = Counter()
    cache = {}
    for tau in set_partitions(range(2 * k)):
        where = {}
        for i, b in enumerate(tau):
            for s in b:
                where[s] = i
        edges = [(where[2 * a], where[2 * a + 1]) for a in range(k)]
        if any(a == b for a, b in edges):
            skipped['loop'] += 1
            continue
        v = len(tau)
        if any(len(c) == 1 for c in components(edges, v)):
            skipped['single edge'] += 1
            continue
        key = (v, tuple(sorted(tuple(sorted(e)) for e in edges)))
        if key not in cache:
            cache[key] = canon(edges, v)
        count[cache[key]] += 1
    assert set(count) == set(canon_named), (len(count), len(canon_named))
    table = {}
    for c, N in count.items():
        name = canon_named[c]
        deg = Counter()
        for a, b in c:
            deg[a] += 1
            deg[b] += 1
        degs = tuple(sorted(deg.values(), reverse=True))
        table[name] = dict(N=N, deg=degs, kappa=kappa_of_blocks(degs), edges=c)
    return {name: table[name] for name in ORDER}, dict(skipped)


# ---------------------------------------------------------------------------------------------------------------- projections
def proj_entries(n):
    """entries of P_L and P_E on pairs, by relation (equal, sharing one index, disjoint).
    P_L = F^T F/(n-2) - (4/(n(n-2))) J, (F^T F)_{ef} = |e cap f|;  P_E = Id - (2/(n(n-1))) J - P_L"""
    inter = {'eq': 2, 'adj': 1, 'dis': 0}
    PL = {r: Fr(inter[r], n - 2) - Fr(4, n * (n - 2)) for r in inter}
    PE = {r: Fr(1 if r == 'eq' else 0) - Fr(2, n * (n - 1)) - PL[r] for r in inter}
    return {'E': PE, 'L': PL}


def pattern(*pairs):
    c = Counter()
    for a, b in pairs:
        c[a] += 1
        c[b] += 1
    return tuple(sorted(c.values(), reverse=True))


def relation(e, f):
    k = len(set(e) & set(f))
    return {2: 'eq', 1: 'adj', 0: 'dis'}[k]


def pair_forms(n):
    """dict A -> (coefficients of E|P_A B|^2 over PAT4, coefficients of E|P_A B|^4 over PAT8)"""
    P = proj_entries(n)
    pairs = list(itertools.combinations(range(n), 2))
    N = len(pairs)
    rep = {'eq': ((0, 1), (0, 1)), 'adj': ((0, 1), (0, 2)), 'dis': ((0, 1), (2, 3))}
    orb = {'eq': N, 'adj': N * 2 * (n - 2), 'dis': N * ((n - 2) * (n - 3) // 2)}
    assert sum(orb.values()) == N * N
    cnt = {}
    for r1, (e, f) in rep.items():
        c = {r2: Counter() for r2 in rep}
        for g in pairs:
            for h in pairs:
                c[relation(g, h)][pattern(e, f, g, h)] += 1
        cnt[r1] = c
    res = {}
    for A in ('E', 'L'):
        q2 = {p: Fr(0) for p in PAT4}
        q4 = {p: Fr(0) for p in PAT8}
        for r1 in rep:
            q2[pattern(*rep[r1])] += P[A][r1] * orb[r1]
            for r2 in rep:
                for p, c in cnt[r1][r2].items():
                    q4[p] += P[A][r1] * P[A][r2] * orb[r1] * c
        res[A] = (q2, q4)
    return res


def cubic_gram(n):
    """Gamma^(k)_{pq} = <1_p, (P_E^{(3-k)} x P_L^{(k)}) 1_q>, k = 0..3, exact, with |T_k|^2 = sum t_p t_q Gamma^(k)_{pq}"""
    pairs = list(itertools.combinations(range(n), 2))
    N = len(pairs)
    inc = np.zeros((N, n), dtype=np.int64)
    for i, (a, b) in enumerate(pairs):
        inc[i, a] = inc[i, b] = 1
    FF = inc @ inc.T
    D = n * (n - 1) * (n - 2)
    PL = n * (n - 1) * FF - 4 * (n - 1)
    PE = D * np.eye(N, dtype=np.int64) - 2 * (n - 2) - PL
    assert (PL @ PL == D * PL).all() and (PE @ PE == D * PE).all() and (PE @ PL == 0).all()
    assert np.trace(PL) == D * (n - 1) and np.trace(PE) == D * (n * (n - 3) // 2)
    # pattern index of (e1, e2, e3)
    deg = inc[:, None, None, :] + inc[None, :, None, :] + inc[None, None, :, :]
    s = -np.sort(-deg.astype(np.int8), axis=-1)[..., :6]
    code = np.zeros(s.shape[:-1], dtype=np.int64)
    for i in range(6):
        code = code * 4 + s[..., i]
    codes = {sum(v * 4 ** (5 - i) for i, v in enumerate(p)): j for j, p in enumerate(PAT6)}
    idx = np.full(code.shape, -1, dtype=np.int64)
    for c, j in codes.items():
        idx[code == c] = j
    assert (idx >= 0).all()
    counts = [int((idx == j).sum()) for j in range(len(PAT6))]
    m = len(PAT6)
    row = max(int(np.abs(PL).sum(1).max()), int(np.abs(PE).sum(1).max()))
    assert row ** 3 * N ** 3 < 9 * 10 ** 18, "int64 range"
    gram = []
    for k in range(4):
        slots = [PE] * (3 - k) + [PL] * k
        G = [[None] * m for _ in range(m)]
        for q in range(m):
            t = (idx == q).astype(np.int64)
            t = np.tensordot(slots[0], t, axes=(1, 0))
            t = np.moveaxis(np.tensordot(slots[1], t, axes=(1, 1)), 0, 1)
            t = np.moveaxis(np.tensordot(slots[2], t, axes=(1, 2)), 0, 2)
            for p in range(m):
                G[p][q] = Fr(int(t[idx == p].sum()), D ** 3)
        for p in range(m):
            for q in range(m):
                assert G[p][q] == G[q][p]
        gram.append(G)
    return gram, counts


# -------------------------------------------------------------------------------------------------------- homomorphism sums
def homs(Y):
    """the 15 homomorphism sums of a symmetric matrix with zero diagonal (numpy; exact for integer/object arrays)"""
    Y2 = Y @ Y
    r = Y.sum(1)
    sq = Y * Y
    d = sq.sum(1)
    Yr = Y @ r
    cub = (sq * Y).sum(1)
    trY2 = d.sum()
    rr = (r * r).sum()
    return {
        'K2^4': (sq * sq).sum(),
        'P3(3,1)': (cub * r).sum(),
        'P3(2,2)': (d * d).sum(),
        'K3(2,1,1)': (sq * Y2).sum(),
        'P4(2,1,1)': (d * Yr).sum(),
        'P4(1,2,1)': (r * (sq @ r)).sum(),
        'K13(2,1,1)': (d * r * r).sum(),
        'C4': (Y2 * Y2).sum(),
        'paw': ((Y2 * Y).sum(1) * r).sum(),
        'P5': (Yr * Yr).sum(),
        'K14': (r ** 4).sum(),
        'fork': (r * r * Yr).sum(),
        'K2^2+K2^2': trY2 * trY2,
        'K2^2+P3': trY2 * rr,
        'P3+P3': rr * rr,
    }


def hom_brute(edges, Y):
    """sum over all maps V -> [n] of the product of Y over the edges, by einsum"""
    v = nverts(edges)
    letters = 'abcdefgh'
    spec = ','.join(letters[a] + letters[b] for a, b in edges)
    return np.einsum(spec + '->', *([Y] * len(edges)), optimize=False)
