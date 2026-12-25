"""Exact finite tests for Section 7 of the paper
"Exponential precision for the number of antichains in every hypergrid":
the truncation and the regular completion in the proof of Theorem 3, and the
return bounds in the proof of Lemma 15.

Python 3.10 or later, standard library only. Run as: python3 completion.py
Do not use the -O flag. This program imports check.py from the same directory.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction as F
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check import bits, independent, ys

assert __debug__
count = Counter()
rng = random.Random(40703)


def binary(k, a):
    for I in combinations(range(k), a):
        yield tuple(int(i in I) for i in range(k))


def complete(points, edges, d):
    # The graph H of the proof of Theorem 3 for the graph G' with the given
    # points and edges. Factors that no vertex uses are omitted. The proof
    # includes them, which only repeats the same graph.
    N = len(points)
    deficit = [d]*N
    for i, j in edges:
        deficit[i] -= 1
        deficit[j] -= 1
    assert min(deficit) >= 0
    rs = sorted(set(deficit)-{0})
    factors = [list(binary(d+r-1, d-1)) for r in rs]
    copies = list(product(*factors))
    M = len(copies)
    verts = set()
    graph = defaultdict(set)

    def join(x, z):
        assert z not in graph[x] and x not in graph[z]
        assert sum(abs(a-b) for a, b in zip(x, z)) == 1
        graph[x].add(z)
        graph[z].add(x)
    for s in copies:
        old = [x + sum(s, ()) for x in points]
        verts.update(old)
        for i, j in edges:
            join(old[i], old[j])
        for i, r in enumerate(deficit):
            if not r:
                continue
            k = rs.index(r)
            for slot, b in enumerate(s[k]):
                if not b:
                    a = s[k][:slot]+(1,)+s[k][slot+1:]
                    new = points[i]+sum(s[:k] + (a,) + s[k+1:], ())
                    join(old[i], new)
    assert len(verts) == M*N
    assert len(graph)*d == 2*M*(N*d-len(edges))
    assert set(map(len, graph.values())) == {d}
    assert all(neighbors <= verts for x, neighbors in graph.items() if x not in verts)
    assert sum(len(graph[x] & verts) for x in verts) == 2*M*len(edges)
    count['regular completions'] += 1
    count['vertices of completions'] += len(graph)
    # Closed walks from some vertices of H, of both kinds.
    allv = sorted(graph)
    for x in allv[::max(1, len(allv)//4)][:5]:
        H = Counter([x])
        prev = 1
        for j in range(1, 11):
            T = Counter()
            for u, m in H.items():
                for v in graph[u]:
                    T[v] += m
            H = T
            if j % 2:
                assert H[x] == 0
            else:
                assert H[x] <= (j*d)**(j//2)
                assert H[x] <= d**2*prev
                prev = H[x]
                count['closed walk bounds in completions'] += 1
    if len(graph) > 19:
        return

    def polynomial(vertices):
        pos = {x: j for j, x in enumerate(vertices)}
        A = [sum(1 << pos[u] for u in graph[x] if u in pos) for x in vertices]
        return Counter(z.bit_count() for z in independent(A, (1 << len(A))-1))
    P = polynomial(allv)
    Q = polynomial([p+sum(copies[0], ()) for p in points])
    for y in ys:
        assert sum(n*y**k for k, n in P.items()) >= sum(n*y**k for k, n in Q.items())**M
        count['partition function comparisons'] += 1


def check():
    for a, b in [(1, 1), (1, 2), (1, 3), (2, 2), (2, 3)]:
        points = list(product(range(a), range(b)))
        E = [(i, j) for i, j in combinations(range(len(points)), 2)
             if sum(abs(x-z) for x, z in zip(points[i], points[j])) == 1]
        for d in (1, 2, 3, 4):
            valid = []
            for mask in range(1 << len(E)):
                edges = [E[i] for i in bits(mask)]
                deg = Counter(i for e in edges for i in e)
                if max(deg.values(), default=0) > d:
                    continue
                valid.append(mask)
                if (a*b <= 4 and (d <= 3 or len(set(deg.values()) | {0}) <= 2)) or (d == 2 and a*b > 4):
                    complete(points, edges, d)
            # A subgraph with maximum degree at most d and at least d w edges.
            for _ in range(60):
                capacity = [F(1) for p in points]
                weight = F(0)
                for i, j in rng.sample(E, len(E)):
                    w = min(capacity[i], capacity[j], F(1, d))*F(rng.randrange(5), 4)
                    capacity[i] -= w
                    capacity[j] -= w
                    weight += w
                assert max(mask.bit_count() for mask in valid) >= d*weight
                count['truncations with at least d w edges'] += 1
    # Proof of Lemma 15: (2k/d)^k <= (2k/d) 4^(1-k) up to k = floor(d/8), the
    # sum 32/(9d), and the bound 2^(-k-1) <= 5/d at k = floor(d/8).
    for d in range(8, 193):
        K = d//8
        assert 8*K <= d and K*16 >= d
        assert F(2*K, d)**K <= F(1, 4**K)
        assert sum(F(2*k, d)**k for k in range(1, K+1)) <= F(32, 9*d)
        assert F(1, 2**(K+1)) <= F(5, d)
        assert F(32, 9*d)+F(1, 2**(K+1)) < F(9, d)
        count['return sums in Lemma 15'] += 1
    for key, value in sorted(count.items()):
        print('pass', key, value)
    print('PASS, all arithmetic exact')


if __name__ == '__main__':
    check()
