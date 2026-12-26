# part3.py - the final inequality (20) of the paper with the graph-sum quartic bound.
import math, time
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
from core import *
from interp import *
import combi
from combi import ORDER, PAT4, PAT6, PAT8

F2A = lambda x: arb(fmpq(int(x.numerator), int(x.denominator)))
RHOS = [fmpq(1, k) for k in (60, 80, 100, 130, 170, 220, 300, 400)]
PALL0 = PAT0 + PAT4 + PAT6 + PAT8
PALL1 = PAT0 + PAT4 + PAT6


class Tables:
    def __init__(self, n):
        self.n = n
        self.graph, _ = combi.graph_table()
        self.pf = combi.pair_forms(n)
        gram, _ = combi.cubic_gram(n)
        self.dE, self.dL = n * (n - 3) // 2, n - 1
        self.q2 = {A: [F2A(self.pf[A][0][p]) for p in PAT4] for A in 'EL'}
        self.q4 = {A: [F2A(self.pf[A][1][p]) for p in PAT8] for A in 'EL'}
        self.gram = [[[F2A(x) for x in row] for row in G] for G in gram]
        self.degs = sorted({v['deg'] for v in self.graph.values()})
        idx = {p: i for i, p in enumerate(PAT8)}
        self.kap = {}
        for d in self.degs:
            k = next(v['kappa'] for v in self.graph.values() if v['deg'] == d)
            self.kap[d] = [(idx[p], c) for p, c in k.items()]
        self.types = [(name, self.graph[name]['N'], self.graph[name]['deg']) for name in ORDER]


def hat_weights(nodes):
    """omega_k = int_0^1 (1-t)^3/6 hat_k(t) dt, exact"""
    def I(a, b, l0, l1):                 # int_a^b (1-t)^3/6 (l0 + l1 t) dt
        # expand (1-t)^3 = 1 - 3t + 3t^2 - t^3
        c = [Fr(1), Fr(-3), Fr(3), Fr(-1)]
        p = [Fr(0)] * 5
        for i, x in enumerate(c):
            p[i] += x * l0
            p[i + 1] += x * l1
        return sum(x * (b ** (i + 1) - a ** (i + 1)) / (i + 1) for i, x in enumerate(p)) / 6
    w = [Fr(0)] * len(nodes)
    for k in range(len(nodes) - 1):
        a, b = nodes[k], nodes[k + 1]
        w[k] += I(a, b, b / (b - a), Fr(-1) / (b - a))
        w[k + 1] += I(a, b, -a / (b - a), Fr(1) / (b - a))
    assert sum(w) == Fr(1, 24)
    return w


def default_nodes():
    return [Fr(k, 40) for k in range(20)] + [Fr(k, 20) for k in range(10, 21)]


class Sampler:
    """samples of the scalar functions of mu needed in (20) at s_M = j/Nm, and rigorous enclosures on cells"""

    def __init__(self, T, Nm, q=5):
        self.T, self.n, self.Nm, self.q = T, T.n, Nm, q
        self.fac = fmpq(self.n, self.n - 1)
        self.val, self.Bs = {}, {}

    def derived(self, m0, m1):
        T = self.T
        F0, F1 = m0[0], m1[0]
        e0 = [x / F0 for x in m0]
        e1 = [x / F1 for x in m1]
        D4 = [e1[1 + i] - e0[1 + i] for i in range(3)]
        t = [(e1[4 + i] - e0[4 + i]) / 6 for i in range(7)]
        e8 = e0[11:]
        out = []
        for A, d in (('E', T.dE), ('L', T.dL)):
            out.append(sum((c * x for c, x in zip(T.q2[A], D4)), arb(0)) / (2 * d))
        for k in range(4):
            s = arb(0)
            G = T.gram[k]
            for p in range(7):
                r = arb(0)
                for u in range(7):
                    r = r + G[p][u] * t[u]
                s = s + t[p] * r
            out.append(s)
        for A in 'EL':
            out.append(sum((c * x for c, x in zip(T.q4[A], e8)), arb(0)))
        for d in T.degs:
            out.append(sum((e8[i] * c for i, c in T.kap[d]), arb(0)))
        return out, F0

    def value(self, j):
        if j not in self.val:
            mu = self.fac * fmpq(j, self.Nm)
            m0, m1, _ = moments(self.n, mu, 1 - mu, PALL0, PALL1)
            self.val[j] = self.derived(m0, m1)
        return self.val[j]

    def bounds(self, j, block=16):
        """Cauchy bounds B for the derived functions on {dist(mu, hull of nodes) <= rho}"""
        block = max(1, min(block, 2 * (13 * self.Nm // 3200 - self.q)))      # keeps the total radius near rho + 13/3200
        blk = j // block
        if blk in self.Bs:
            return self.Bs[blk]
        T, n = self.T, self.n
        lo, hi = blk * block - self.q, (blk + 1) * block + self.q
        mc = self.fac * fmpq(lo + hi, 2 * self.Nm)
        P1a = PAT0 + PAT4 + PAT6 + [(1, 1)]
        c0, c1, _ = moments(n, mc, 1 - mc, [()], [()])
        N = n * (n - 1) // 2
        for rho in RHOS:                       # the largest radius for which the two normalising integrals stay away from 0
            rad = rho + self.fac * fmpq(hi - lo, 2 * self.Nm)
            if not 1 - (mc + rad) + (mc + rad) / n > 0:
                continue
            p0, _, pa = moments(n, mc + rad, 1 - mc - rad, PALL0, [], P1a)
            _, _, ma = moments(n, mc - rad, 1 - mc + rad, [()], [], P1a)
            den0 = 2 * c0[0] - p0[0]
            den1 = c1[0] - arb(rad) * N * (pa[-1] + ma[-1])
            if den0 > c0[0] / 5 and den1 > c1[0] / 5:
                break
        else:
            raise AssertionError("analyticity radius")
        b0 = [(x / den0).upper() for x in p0]
        b1 = [((x + y) / den1).upper() for x, y in zip(pa, ma)]
        out = []
        D4 = [b1[1 + i] + b0[1 + i] for i in range(3)]
        t = [(b1[4 + i] + b0[4 + i]) / 6 for i in range(7)]
        b8 = b0[11:]
        for A, d in (('E', T.dE), ('L', T.dL)):
            out.append(sum((abs(c) * x for c, x in zip(T.q2[A], D4)), arb(0)) / (2 * d))
        for k in range(4):
            out.append(sum((abs(T.gram[k][p][u]) * t[p] * t[u] for p in range(7) for u in range(7)), arb(0)))
        for A in 'EL':
            out.append(sum((abs(c) * x for c, x in zip(T.q4[A], b8)), arb(0)))
        for d in T.degs:
            out.append(sum((b8[i] * abs(c) for i, c in T.kap[d]), arb(0)))
        self.Bs[blk] = ([x.upper() for x in out], rho)
        return self.Bs[blk]

    def cell(self, j):
        """enclosures of the derived functions for s_M in [j/Nm, (j+1)/Nm]; lower bound of F_0 (increasing in mu)"""
        q = self.q
        samp = [self.value(j + k) for k in range(-q + 1, q + 1)]
        B, rho = self.bounds(j)
        wr = arb(self.fac * fmpq(1, self.Nm) / rho)
        nf = len(B)
        out = [cell_range([s[0][i] for s in samp], q, B[i], wr) for i in range(nf)]
        T = self.T
        return dict(aE=out[0], aL=out[1], T2=out[2:6], q4E=out[6], q4L=out[7], kap=dict(zip(T.degs, out[8:])), F0=self.value(j)[1].lower())


def hom_ranges(n, a, b):
    """enclosures of the 15 homomorphism sums for |y| = 1, sum y = 0, chi in [a, b] (exact rationals), as in the lemma of the paper on the ranges of the graph sums"""
    A, Bb = arb(fmpq(a)), arb(fmpq(b))
    chi = A.union(Bb)
    x = (A * A).union(Bb * Bb)                                   # chi^2
    r2 = (n - 2) * x
    rho = arb(n - 2).sqrt() * chi
    q = 1 - r2 / n
    N = arb(fmpq(n * (n - 1), 2))
    nn = arb(n)
    f = arb(fmpq(n - 2, n - 1))
    kap = (2 * q * f).sqrt()
    pm = lambda z: z.abs_upper() * UNIT
    span = lambda lo, hi: lo.lower().union(hi.upper())
    s2 = arb(2).sqrt()
    tau = f * f * (1 + arb(fmpq(1, (n - 2) ** 3)))
    return {
        'K2^4': span(2 / N, arb(2)),
        'P3(3,1)': pm(s2 * rho),
        'P3(2,2)': span(4 / nn, arb(2)),
        'K3(2,1,1)': pm(f),
        'P4(2,1,1)': 2 * r2 / n + pm((2 - 4 / nn).sqrt() * kap * rho),
        'P4(1,2,1)': span(-r2, r2 * (n - 2) / n),
        'K13(2,1,1)': span(r2 * r2 / (n * (n - 1)), r2),
        'C4': span(4 * q * q / (n - 1) + 2 * (1 - q) ** 2, 4 * q * q * tau + 8 * q * (1 - q) * f + 2 * (1 - q) ** 2),
        'paw': pm(f.sqrt() * rho),
        'P5': span(r2 * r2 / n, kap * kap * r2 + r2 * r2 / n),
        'K14': span(r2 * r2 / n, r2 * r2 * arb(fmpq(n * n - 3 * n + 3, n * (n - 1)))),
        'fork': r2 * r2 / n + pm(r2 * rho * kap * (n - 2) / arb(n * (n - 1)).sqrt()),
        'K2^2+K2^2': arb(4),
        'K2^2+P3': 2 * r2,
        'P3+P3': r2 * r2,
    }


class Band:
    """numerators of the remainder at s_+: raw moments of w_+ for the nodes t_k, case (i)"""

    def __init__(self, T, sp, nodes=None):
        n = T.n
        self.T, self.sp = T, sp
        nodes = nodes or default_nodes()
        om = hat_weights(nodes)
        self.om0 = F2A(om[0])
        mu = fmpq(n, n - 1) * sp
        lam = 1 - sp
        tot = [arb(0)] * len(PAT8)
        for t, w in list(zip(nodes, om))[1:]:
            tq = fmpq(int(t.numerator), int(t.denominator))
            if t == 1:
                m0 = dirichlet_moments(n, arb(lam), PAT8)
            else:
                m0, _, _ = moments(n, (1 - tq) * mu, (1 - tq) * (1 - mu) + tq * lam, PAT8)
            wa = F2A(w)
            tot = [x + wa * y for x, y in zip(tot, m0)]
        self.kap = {d: sum((tot[i] * c for i, c in T.kap[d]), arb(0)) for d in T.degs}
        self.q4 = {A: sum((c * x for c, x in zip(T.q4[A], tot)), arb(0)) for A in 'EL'}


def c4_graph(T, cell, band, ranges):
    """upper bound of E_0 R(W)/eps^4 from the graph sums: (1/16) sum N max(K hom)"""
    K = {d: band.om0 * cell['kap'][d] + band.kap[d] / cell['F0'] for d in T.degs}
    res = []
    for R in ranges:
        s = arb(0)
        for name, N, d in T.types:
            s = s + (K[d] * N * R[name]).upper()
        res.append((s / 16).upper())
    return res


def c4_paper(T, cell, band, chis):
    fE = (band.om0 * cell['q4E'] + band.q4['E'] / cell['F0']) / T.dE
    fL = (band.om0 * cell['q4L'] + band.q4['L'] / cell['F0']) / T.dL
    a, b = max(fE.upper(), arb(0)).root(4), max(fL.upper(), arb(0)).root(4)
    return [((a * cb + b * ch) ** 4).upper() for (_, ch, _, _, cb, _) in chis]


def c3(T, cell, chis):
    th = []
    for k in range(4):
        d = T.dE if k <= 2 else T.dL
        th.append((max(cell['T2'][k].upper(), arb(0)) / d).sqrt())
    res = []
    for (_, ch, _, _, cb, _) in chis:
        res.append((th[0] * cb ** 3 + 3 * th[1] * cb ** 2 * ch + 3 * th[2] * cb * ch ** 2 + th[3] * ch ** 3).upper())
    return res


def chi_grid(nchi, sub):
    """list of (chi_lo, chi_hi, chi_lo^2, chi_hi^2, upper bound of chibar, index of the coarse interval) and exact ends"""
    out, ends = [], []
    for m in range(nchi * sub):
        a, b = fmpq(m, nchi * sub), fmpq(m + 1, nchi * sub)
        A, B = arb(a), arb(b)
        out.append((A, B, A * A, B * B, (1 - A * A).sqrt().upper(), m // sub))
        ends.append((a, b))
    return out, ends
