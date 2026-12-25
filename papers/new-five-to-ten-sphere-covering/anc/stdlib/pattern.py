# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""Exact combinatorics of the edge projections, by sums over index configurations (not power sums).

Pairs e = {i, j} index R^N.  P_L[e,f] = (|e cap f| - 4/n)/(n-2),  P_E[e,f] = [e=f] - 1/N - P_L[e,f].
A product B_e B_f ... of entries of B = (xi_i xi_j) is xi^(multiset union); by the symmetry of the measures its moment
depends only on the pattern = sorted vertex multiplicities.  We compute:
  quad[A]   : D|P_A B|^2      = sum_{e,f} P_A[e,f] D[B_e B_f]                     (patterns of degree 4)
  quart[A]  : E|P_A B|^4      = sum_{e,f,g,h} P_A[e,f] P_A[g,h] E[B_e B_f B_g B_h]  (degree 8)
  cub[k]    : theta_k^2 = ||T_k(a0, ., .)||_F^2 / |a0|^2 for a0 in the first-slot space, as a quadratic form in the
              degree-6 pattern moments D_p, T = D[B x B x B]/6, T_k = (P_{V1} x P_{V2} x P_{V3}) T.
"""
from fractions import Fraction as F
from itertools import combinations
import json
import os

def pat(*prs):
    cnt = {}
    for p in prs:
        for v in p:
            cnt[v] = cnt.get(v, 0) + 1
    return tuple(sorted(cnt.values(), reverse=True))

class Patterns:

    def __init__(self, n):
        self.n = n
        self.pairs = list(combinations(range(n), 2))
        self.N = len(self.pairs)
        self.dE, self.dL = (n * (n - 3) // 2, n - 1)
        self.sig = n * (n - 1) * (n - 2)

    def PL(self, t):
        n = self.n
        return (F(t) - F(4, n)) / (n - 2)

    def PE(self, t):
        return (1 if t == 2 else 0) - F(1, self.N) - self.PL(t)

    def P(self, A, t):
        return self.PE(t) if A == 'E' else self.PL(t)

    def sP_int(self, A, t):
        """sigma P_A as an integer"""
        n = self.n
        v = self.P(A, t) * self.sig
        assert v.denominator == 1
        return int(v)

    def quad(self, A):
        n, N = (self.n, self.N)
        return {(2, 2): N * self.P(A, 2), (2, 1, 1): N * 2 * (n - 2) * self.P(A, 1), (1, 1, 1, 1): N * (N - 1 - 2 * (n - 2)) * self.P(A, 0)}

    def quart(self, A):
        n, N = (self.n, self.N)
        reps = [(((0, 1), (0, 1)), N, 2), (((0, 1), (0, 2)), N * 2 * (n - 2), 1), (((0, 1), (2, 3)), N * (N - 1 - 2 * (n - 2)), 0)]
        out = {}
        for (e, f), cnt, t in reps:
            w = cnt * self.P(A, t)
            for g in self.pairs:
                for h in self.pairs:
                    tt = len(set(g) & set(h))
                    p = pat(e, f, g, h)
                    out[p] = out.get(p, 0) + w * self.P(A, tt)
        return {k: v for k, v in out.items() if v != 0}

    def proj_matrix(self, A):
        prs = self.pairs
        return [[self.sP_int(A, len(set(e) & set(f))) for f in prs] for e in prs]

    def first_vectors(self, A):
        """two vectors of the subspace A (integer entries), the second a column of sigma P_A"""
        prs = self.pairs
        idx = {p: i for i, p in enumerate(prs)}
        v = [0] * self.N
        if A == 'E':
            for p, s in (((0, 1), 1), ((0, 2), -1), ((1, 3), -1), ((2, 3), 1)):
                v[idx[p]] = s
        else:
            for j in range(2, self.n):
                v[idx[0, j]] = 1
                v[idx[1, j]] = -1
        col = [self.sP_int(A, len(set(e) & {0, 1})) for e in prs]
        return (v, col)

    def cubic_forms(self, which=0):
        """for k = 0..3 the 7x7 Fraction matrix G_k with theta_k^2 = D^T G_k D, using the first-slot vector number `which`"""
        prs, N = (self.pairs, self.N)
        PEm, PLm = (self.proj_matrix('E'), self.proj_matrix('L'))
        pats6 = sorted({pat(e1, e2, e3) for e1 in prs[:1] for e2 in prs for e3 in prs} | {pat(e1, e2, e3) for e1 in prs for e2 in prs[:1] for e3 in prs}, reverse=True)
        allp = set()
        for e2 in prs:
            for e3 in prs:
                allp.add(pat((0, 1), e2, e3))
                allp.add(pat((0, 1), (2, 3), e3))
                allp.add(pat((0, 1), (0, 2), e3))
        pats6 = sorted(allp, reverse=True)
        pindex = {p: i for i, p in enumerate(pats6)}
        spaces = [('E', 'E', 'E'), ('E', 'E', 'L'), ('E', 'L', 'L'), ('L', 'L', 'L')]
        res = []
        cache_M = {}
        for k, (V1, V2, V3) in enumerate(spaces):
            a0 = self.first_vectors(V1)[which]
            a2 = sum((x * x for x in a0))
            if V1 not in cache_M:
                Ms = [[[0] * N for _ in range(N)] for _ in pats6]
                supp = [(i, x) for i, x in enumerate(a0) if x]
                for i1, x in supp:
                    e1 = prs[i1]
                    for i2, f2 in enumerate(prs):
                        row = [Ms[q][i2] for q in range(len(pats6))]
                        for i3, f3 in enumerate(prs):
                            row[pindex[pat(e1, f2, f3)]][i3] += x
                cache_M[V1] = Ms
            Ms = cache_M[V1]
            P2 = PEm if V2 == 'E' else PLm
            P3 = PEm if V3 == 'E' else PLm
            P3t = [list(col) for col in zip(*P3)]
            Xs = []
            for q in range(len(pats6)):
                Y = matmul(P2, Ms[q])
                Xs.append(matmul_t(Y, P3t))
            G = [[None] * len(pats6) for _ in pats6]
            for p in range(len(pats6)):
                for q in range(len(pats6)):
                    tr = 0
                    Mp, Xq = (Ms[p], Xs[q])
                    for i in range(N):
                        tr += sum((a * b for a, b in zip(Mp[i], Xq[i])))
                    G[p][q] = F(tr, 36 * self.sig * self.sig * a2)
            res.append(G)
        return (pats6, res)

def matmul(A, B):
    Bt = [list(c) for c in zip(*B)]
    return [[sum((a * b for a, b in zip(r, c))) for c in Bt] for r in A]

def matmul_t(A, Bt):
    """A . B where Bt is the transpose of B"""
    return [[sum((a * b for a, b in zip(r, c))) for c in Bt] for r in A]

def load_or_make(n, folder):
    """exact data for n, cached as JSON of fraction strings"""
    path = os.path.join(folder, 'patterns_n%d.json' % n)
    if os.path.exists(path):
        d = json.load(open(path))
        conv = lambda m: {tuple(json.loads(k)): F(v) for k, v in m.items()}
        pats6 = [tuple(p) for p in d['pats6']]
        cub = [[[F(x) for x in row] for row in G] for G in d['cub']]
        return dict(quad={A: conv(d['quad'][A]) for A in 'EL'}, quart={A: conv(d['quart'][A]) for A in 'EL'}, pats6=pats6, cub=cub, cub_alt=[[[F(x) for x in row] for row in G] for G in d['cub_alt']])
    pt = Patterns(n)
    quad = {A: pt.quad(A) for A in 'EL'}
    quart = {A: pt.quart(A) for A in 'EL'}
    pats6, cub = pt.cubic_forms(0)
    pats6b, cub_alt = pt.cubic_forms(1)
    assert pats6b == pats6
    enc = lambda m: {json.dumps(list(k)): str(v) for k, v in m.items()}
    json.dump(dict(quad={A: enc(quad[A]) for A in 'EL'}, quart={A: enc(quart[A]) for A in 'EL'}, pats6=[list(p) for p in pats6], cub=[[[str(x) for x in row] for row in G] for G in cub], cub_alt=[[[str(x) for x in row] for row in G] for G in cub_alt]), open(path, 'w'))
    return dict(quad=quad, quart=quart, pats6=pats6, cub=cub, cub_alt=cub_alt)
