"""Exact finite tests for the paper
"Exponential precision for the number of antichains in every hypergrid".

Python 3.10 or later, standard library only. Run as: python3 check.py
Do not use the -O flag, since every test is an assertion.
All arithmetic is in integers and rational numbers. No proof depends on these tests.
See README.txt for what is tested.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
from collections import Counter, defaultdict
import random

assert __debug__
ys = (F(1, 2), F(1), F(2), F(50))
rng = random.Random(25122026)
counts = Counter()
failed_variants = Counter()


def bits(mask):
    while mask:
        i = (mask & -mask).bit_length() - 1
        yield i
        mask ^= 1 << i


def subs(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask


def unions(neighbors, mask):
    z = 0
    for i in bits(mask):
        z |= neighbors[i]
    return z


def independent(neighbors, allowed):
    if not allowed:
        yield 0
        return
    v = next(bits(allowed))
    left = allowed ^ (1 << v)
    yield from independent(neighbors, left)
    for tail in independent(neighbors, left & ~neighbors[v]):
        yield (1 << v) | tail


# ---------------------------------------------------------------------------
# Section 6: Lemma 12, the identities (9) to (12), and the refinement steps
# (13) to (16) in the proof of Theorem 2, on small weighted graphs.
# ---------------------------------------------------------------------------

def graph(n, edges):
    # Random fractional matching with weights that are multiples of 1/128.
    # Zero weights on edges are allowed.
    R = 128
    W = [[0] * n for _ in range(n)]
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    for i, j in edges:
        W[i][j] = W[j][i] = rng.randint(0, R // max(adj[i].bit_count(), adj[j].bit_count()))
    deg = list(map(sum, W))
    assert max(deg, default=0) <= R
    p = (1 << n) - 1
    B = n * R - sum(deg) // 2          # beta = N - w, in units of 1/R
    sets = list(independent(adj, p))
    assert set(sets) == {I for I in range(p + 1) if not (unions(adj, I) & I)}
    # Lemma 12 with b = 1/10, which satisfies (8) at the four test activities.
    extensions = {I: max(U.bit_count() for U in sets if not I & ~U) for I in sets}
    for y in ys:
        q = 1 + y
        assert ((1 / q + y / q**2)**10) * q <= 1
        for s in range(n + 1):
            z = sum(y**I.bit_count() for I in sets if extensions[I] <= s)
            assert z**10 <= q**(9 * n + s)
            failed_variants['Lemma 12 with b = 1'] += z > q**s
            counts['Lemma 12 inequalities'] += 1
    U0 = max(sets, key=int.bit_count)
    for U in sets:
        m = B - R * U.bit_count()      # defect mu(U), in units of 1/R
        d = [sum(W[v][j] for j in bits(U)) for v in range(n)]      # T 1_U
        # (10) and (11)
        assert m == sum(R - deg[v] for v in bits(p ^ U)) + sum(
            W[i][j] for i, j in edges if not (U >> i | U >> j) & 1)
        assert sum(R - d[v] for v in bits(p ^ U)) <= 2*m
        # (9) with the plus sign, and (12)
        f = [((U >> v) & 1) - ((U0 >> v) & 1) for v in range(n)]
        energy = sum(x*x*R for x in f) + sum(2*W[i][j]*f[i]*f[j] for i, j in edges)
        assert energy == sum((R-deg[i])*f[i]**2 for i in range(n)) + sum(
            W[i][j]*(f[i]+f[j])**2 for i, j in edges)
        assert 0 <= energy <= m + B - R * U0.bit_count() <= 2*m
        failed_variants['(12) with a minus sign'] += 2*R*sum(x*x for x in f)-energy > 2*m
        counts['identities (9) to (12)'] += 1
        # The steps (13) to (16), with the actual squared error err in place
        # of alpha xi, for z = T 1_U and for z perturbed in one coordinate.
        for case in (0, 1):
            z = d.copy()
            if case:
                v = rng.randrange(n)
                z[v] = R//4 if z[v] > R//4 else R//4+1
            err = sum((a-b)**2 for a, b in zip(z, d))
            Z = Z0 = sum(1 << v for v in range(n) if 4*z[v] <= R)      # Omega_0
            assert (U & ~Z).bit_count()*R*R <= 16*err
            assert (Z & ~U).bit_count()*R*R <= 4*m*R+16*err
            seeds = 0
            delta = 1   # in units of 1/R
            while True:
                high = [u for u in bits(U) if sum(W[u][j] for j in bits(Z)) > delta]
                if not high:
                    break
                u = rng.choice(high)
                removed = adj[u] & Z
                assert not removed & U and removed.bit_count()*max(W[u]) > delta
                seeds |= 1 << u
                Z &= ~removed
            assert Z == Z0 & ~unions(adj, seeds)
            V = sum(1 << v for v in range(n) if sum(W[v][j] for j in bits(Z)) <= delta)
            V &= ~unions(adj, seeds)                                   # V_*
            assert U & ~V == 0
            extra = (V & ~Z).bit_count()
            assert extra * R*R <= 320*err
            internal = sum(W[i][j] for i, j in edges if (V >> i & V >> j) & 1)
            assert V.bit_count()*R <= B + internal
            assert internal <= extra*R + delta*(Z0 & ~U).bit_count()
            counts['refinement steps (13) to (16)'] += 1
            counts['nonempty seed sets'] += bool(seeds)


def graph_checks():
    for n in range(1, 6):
        E = list(combinations(range(n), 2))
        for mask in range(1 << len(E)):
            graph(n, [E[i] for i in bits(mask)])
            counts['graphs with at most five vertices'] += 1
    for n in (7, 9):
        for _ in range(20):
            graph(n, [e for e in combinations(range(n), 2) if rng.randrange(4) == 0])
            counts['random graphs'] += 1
    # The choice of constants and the last display of the proof of Theorem 2.
    b, alpha, delta, eta = F(1, 10), F(1, 50000), F(1, 512), F(1, 1000)
    assert 320*alpha+5*delta <= b/4
    assert 2*eta**2/(1-eta) <= alpha/2
    for m, tau in product([0, 1, 10, 31], [F(1, 20), 1, 15]):
        assert b*(m+tau)/4-b*m == b*tau-3*b*(m+tau)/4


def spectral_checks():
    # Lemma 13: closed walks of length 2k from the origin of the integer lattice.
    for n in range(1, 31):
        if n == 1:
            a = [comb(2*k, k) for k in range(10)]
        else:
            a = [sum(comb(2*k, 2*j)*comb(2*j, j)*a[k-j] for j in range(k+1)) for k in range(10)]
        for k in range(1, 10):
            assert a[k] <= (4*k*n)**k
            counts['closed walk bounds'] += 1
    # Proof of Lemma 14: the spectral tail, by the Walsh decomposition on the
    # cubes of dimension 3 and 4 with all weights equal to 1/n.
    for n in (3, 4):
        N = 1 << n
        adj = [sum(1 << (v ^ (1 << i)) for i in range(n)) for v in range(N)]
        U0 = sum(1 << i for i in range(N) if i.bit_count() % 2 == 0)
        eig = [n-2*i.bit_count() for i in range(N)]  # eigenvalues of T, times n
        eta = F(2, 5)
        for U in independent(adj, (1 << N)-1):
            f = [((U >> i) & 1)-((U0 >> i) & 1) for i in range(N)]
            fhat = [sum((-1)**((v & j).bit_count())*f[v] for v in range(N)) for j in range(N)]
            assert sum(u*u for u in fhat) == N*sum(x*x for x in f)
            tail = F(sum(u*u*e*e for u, e in zip(fhat, eig) if abs(e) < eta*n), N*n*n)
            assert tail <= 2*eta**2/(1-eta)*(N//2-U.bit_count())
            counts['spectral tails'] += 1
            counts['strictly positive spectral tails'] += tail > 0
        for k in range(1, 7):
            assert sum(e**(2*k) for e in eig) <= N*(4*k*n)**k


# ---------------------------------------------------------------------------
# Section 3: flows, Lemma 7 and the decomposition in the proof of Lemma 8.
# ---------------------------------------------------------------------------

@lru_cache(None)
def grid(n, t):
    return tuple(product(range(t), repeat=n))


@lru_cache(None)
def layer(n, t, j):
    return tuple(x for x in grid(n, t) if sum(x) == j)


@lru_cache(None)
def flow(t, x):
    # A normalized matching flow on a small grid, used as test data. It is
    # built with a fixed binary splitting of the coordinates by the product
    # rule (14) of Ashkenazi, arXiv:2612.40703v1. flow_checks verifies that
    # it satisfies (2) and (3).
    n = len(x)
    if sum(x) == (t-1)*n:
        return (F(0),)*n
    if n == 1:
        return (F(1),)
    k = (n+1)//2
    s, a = sum(x), sum(x[:k])

    def g(r, l):
        return F(sum(sum(z[:k]) <= l for z in layer(n, t, r)), len(layer(n, t, r)))
    share = (g(s, a)-g(s+1, a))/(g(s, a)-g(s, a-1))
    assert 0 <= share <= 1
    return tuple(share*z for z in flow(t, x[:k]))+tuple((1-share)*z for z in flow(t, x[k:]))


def flow_checks():
    for n, t in [(2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (2, 3), (3, 3), (4, 3), (3, 4), (5, 3), (2, 7)]:
        h = n*(t-1)
        for j in range(h):
            incoming = defaultdict(F)
            for x in layer(n, t, j):
                f = flow(t, x)
                assert sum(f) == 1 and min(f) >= 0
                for i, z in enumerate(f):
                    if z:
                        assert x[i]+1 < t
                        incoming[x[:i]+(x[i]+1,)+x[i+1:]] += z
                counts['test flows, condition (2)'] += 1
            for z in layer(n, t, j+1):
                assert incoming[z] == F(len(layer(n, t, j)), len(layer(n, t, j+1)))
                counts['test flows, condition (3)'] += 1
    # Lemma 5 for t = 2: the flow 1/(n - rank), by rank.
    for n in list(range(1, 61)) + [200, 201, 399, 400, 1000]:
        for j in range(n):
            assert (n-j)*F(1, n-j) == 1
            assert (j+1)*F(1, n-j) == F(comb(n, j), comb(n, j+1))
            if 200*abs(2*j-n) <= 2*n:
                assert F(1, n-j) <= F(3, n)
            counts['Lemma 5 for t = 2, ranks'] += 1


def comparable(x, z):
    return all(i <= j for i, j in zip(x, z))


def transfer_checks():
    # Lemma 7 on pairs of consecutive layers up to the middle, for all
    # disjoint sets B and A minus B.
    for n, t in [(2, 2), (3, 2), (4, 2), (3, 3), (2, 5)]:
        h = n*(t-1)
        for j in range((h+1)//2):
            X = layer(n, t, j)
            Xp = layer(n, t, j+1)
            W = {(i, k): flow(t, x)[next(v for v in range(n) if x[v] != z[v])]
                 for i, x in enumerate(X) for k, z in enumerate(Xp) if comparable(x, z)}
            assert all(sum(W.get((i, k), 0) for i in range(len(X))) <= 1 for k in range(len(Xp)))
            mask = (1 << len(X))-1
            adj = [sum(1 << k for k in range(len(Xp)) if (i, k) in W) for i in range(len(X))]
            N = [unions(adj, s) for s in range(mask+1)]
            for B in subs(mask):
                for A in subs(mask ^ B):  # A is the set X_1 of the proof
                    R = N[A] & ~N[B]      # X_1'
                    w = sum(W.get((i, k), 0) for i in bits(A) for k in bits(R))
                    assert w >= A.bit_count()-N[B].bit_count()+B.bit_count()
                    failed_variants['Lemma 7 without the weight lost to N(B)'] += w < A.bit_count()
                    counts['Lemma 7, weight bounds'] += 1
                    # The partition function of G_1, by direct enumeration.
                    left = list(bits(A))
                    right = list(bits(R))
                    edges = [sum(1 << (len(left)+v) for v, k in enumerate(right) if (i, k) in W) for i in left]
                    edges += [sum(1 << v for v, i in enumerate(left) if (i, k) in W) for k in right]
                    poly = Counter(I.bit_count() for I in independent(edges, (1 << len(edges))-1))
                    for y in ys:
                        q = 1+y
                        lhs = sum(y**s.bit_count()*q**(B.bit_count()-N[B | s].bit_count()) for s in subs(A))
                        rhs = sum(c*y**e for e, c in poly.items())*q**(B.bit_count()-N[B].bit_count()-R.bit_count())
                        assert lhs == rhs
                        counts['Lemma 7, identities'] += 1


def full_grid(n, t):
    sites = grid(n, t)
    h = (t-1)*n
    r = h//2
    levels = [sorted(i for i, x in enumerate(sites) if sum(x) == j) for j in range(h+1)]
    masks = [sum(1 << i for i in L) for L in levels]
    ell = len(levels[r])
    up = [sum(1 << j for j, z in enumerate(sites) if sum(z) == sum(x)+1 and comparable(x, z)) for x in sites]
    down = [sum(1 << j for j, z in enumerate(sites) if sum(x) == sum(z)+1 and comparable(z, x)) for x in sites]
    conflict = [sum(1 << j for j, z in enumerate(sites) if i != j and (comparable(x, z) or comparable(z, x)))
                for i, x in enumerate(sites)]
    full = (1 << len(sites))-1

    # Proof of Lemma 8: propagation of forbidden sets through the layers,
    # compared with direct enumeration of the antichains inside a set D.
    for D in [full, full ^ masks[r-1]] + [rng.getrandbits(len(sites)) for _ in range(6)]:
        direct = list(independent(conflict, D))
        dp_poly = Counter()

        def propagate(ranks, neighbors):
            # Entries (chosen sites, forbidden sites, exponent of q).
            a = [(0, 0, 0)]
            for j in ranks:
                nxt = []
                for I, B, exp in a:
                    for s in subs(D & masks[j] & ~B):
                        B2 = unions(neighbors, B | s)
                        e2 = exp+B.bit_count()-B2.bit_count()
                        assert e2 == -B2.bit_count()
                        nxt.append((I | s, B2, e2))
                a = nxt
            return a
        low = propagate(range(r), up)
        high = propagate(range(h, r, -1), down)
        for I, A, u in low:
            incompatible = unions(conflict, I)
            for J, B, v in high:
                assert bool(A & B) == bool(incompatible & J)
                if A & B:
                    failed_variants['Lemma 8 with incompatible halves kept'] += 1
                    continue
                assert ell+u+v == (masks[r] & ~(A | B)).bit_count()
                for s in subs(D & masks[r] & ~(A | B)):
                    dp_poly[(I | J | s).bit_count()] += 1
        assert dp_poly == Counter(s.bit_count() for s in direct)
        counts['Lemma 8, antichain polynomials of sets D'] += 1
        if D != full:
            continue
        print('grid', (n, t), 'largest layer', ell, 'antichains', len(direct))
        if t == 2 and n <= 5:
            assert len(direct) == (2, 3, 6, 20, 168, 7581)[n]
        if n == 2:
            assert len(direct) == comb(2*t, t)
        if n == 3:
            macmahon = F(1)
            for i, j in product(range(1, t+1), repeat=2):
                macmahon *= F(i+j+t-1, i+j-1)
            assert len(direct) == macmahon
        # The lower bound in the proof of Theorem 1.
        if n >= 3:
            assert len(levels[r-1])*3 >= ell
        for y in ys:
            q = 1+y
            assert sum(a*y**i for i, a in dp_poly.items()) >= q**ell*(1+y/q**n)**len(levels[r-1])
            counts['lower bounds of Theorem 1'] += 1
        regions(n, t, sites, direct)


def regions(n, t, sites, antichains):
    # Lemma 9 for t > m: every antichain lies in the region D(J) of its
    # down-set J, and D(J) has at most m elements on each diagonal.
    diagonals = defaultdict(int)
    for i, x in enumerate(sites):
        diagonals[tuple(v-min(x) for v in x)] |= 1 << i
    assert len(diagonals) == t**n-(t-1)**n <= n*t**(n-1)
    diagonals = list(diagonals.values())
    for m in range(1, t):
        K = -(-t // m)
        assert 2 <= K <= 2*t//m
        lengths = [(j+1)*t//K-j*t//K for j in range(K)]
        assert 1 <= min(lengths) and max(lengths) <= -(-t // K) <= m
        boxes = grid(n, K)
        index = {b: k for k, b in enumerate(boxes)}
        label = [index[tuple(((u+1)*K-1)//t for u in x)] for x in sites]
        assert all(all(v*t//K <= u < (v+1)*t//K for v, u in zip(boxes[b], x)) for x, b in zip(sites, label))
        below = [sum(1 << k for k, c in enumerate(boxes) if comparable(c, b)) for b in boxes]
        shifted = [index.get(tuple(z+1 for z in b)) for b in boxes]
        members = [0]*len(boxes)
        for i, b in enumerate(label):
            members[b] |= 1 << i

        @lru_cache(None)
        def region(occupied):
            J = unions(below, occupied)
            D = 0
            for b in bits(J):
                if shifted[b] is None or not J >> shifted[b] & 1:
                    D |= members[b]
            assert D.bit_count() <= n*m*t**(n-1)
            assert all((D & diagonal).bit_count() <= m for diagonal in diagonals)
            maximal_only = all(below[b] & occupied == 1 << b for b in bits(occupied))
            return D, maximal_only
        for I in antichains:
            occupied = 0
            for i in bits(I):
                occupied |= 1 << label[i]
            D, maximal_only = region(occupied)
            assert I & ~D == 0
            failed_variants['Lemma 9 with only the maximal boxes of J'] += not maximal_only
            counts['Lemma 9, antichains inside their regions'] += 1
        region.cache_clear()


# ---------------------------------------------------------------------------
# Section 4: the count of diagonals in the tails (end of the proof of
# Lemma 9), and the layer inequality in the proof of Theorem 1.
# ---------------------------------------------------------------------------

def exp_upper(x, terms=60):
    """A rational upper bound for exp(x), for a rational 0 <= x < terms."""
    assert 0 <= x < terms
    total, term = F(0), F(1)
    for k in range(terms):
        total += term
        term = term*x/(k+1)
    return total+term/(1-x/(terms+1))


def exp_lower(x, terms=60):
    """A rational lower bound for exp(x), for a rational x >= 0."""
    assert x >= 0
    total, term = F(0), F(1)
    for k in range(terms):
        total += term
        term = term*x/(k+1)
    return total


def layer_sizes(t, nmax):
    """Lists of the layer sizes of [t]^n for 0 <= n <= nmax."""
    out = [[1]]
    for n in range(1, nmax+1):
        prev = out[-1]
        prefix = [0]
        for c in prev:
            prefix.append(prefix[-1]+c)
        size = len(prev)+t-1
        out.append([prefix[min(j, len(prev)-1)+1]-prefix[max(j-t+1, 0)] for j in range(size)])
    return out


def tail_checks():
    for t in (2, 3, 4, 5, 7, 12, 31):
        nmax = 250 if t <= 5 else 40
        sizes = layer_sizes(t, nmax)
        for n in list(range(2, 41)) + ([200, 250] if nmax == 250 else []):
            h = n*(t-1)
            assert sum(sizes[n]) == t**n and len(sizes[n]) == h+1
            r = h//2
            ell = sizes[n][r]
            assert ell == max(sizes[n]) and ell*n >= t**(n-1)
            if n >= 3:
                assert 3*sizes[n][r-1] >= ell
                counts['layer inequality of Theorem 1'] += 1
            for gamma in (F(1, 3), F(1, 4), F(1, 10), F(1, 20), F(1, 200)):
                if gamma*n < 1:
                    continue
                # Points of [t]^(n-1) of rank less than h/2 - gamma h.
                low = sum(c for j, c in enumerate(sizes[n-1]) if 2*j < h-2*gamma*h)
                assert low*exp_upper(gamma**2*n/2) <= t**(n-1)
                failed_variants['tail bound with exponent 4 gamma^2 n'] += low*exp_lower(4*gamma**2*n) > t**(n-1)
                counts['Lemma 9, tail counts'] += 1


if __name__ == '__main__':
    graph_checks()
    spectral_checks()
    flow_checks()
    transfer_checks()
    for n, t in [(2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4)]:
        full_grid(n, t)
    tail_checks()
    assert counts['strictly positive spectral tails'] and counts['nonempty seed sets']
    assert len(failed_variants) == 6 and min(failed_variants.values()) > 0
    for name, k in sorted(counts.items()):
        print('pass', name, k)
    for name, k in sorted(failed_variants.items()):
        print('faulty variant detected', name, k)
    print('PASS, all arithmetic exact')
