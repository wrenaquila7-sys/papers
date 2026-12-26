# part3b.py - the final inequality with the remainder on S_1 kept:
#   D e^W >= p E_1 W^2 + q E_1 W^3 - E_0 W^2/2 - E_0 W^3/6 - E_0 R(W)   for every verified pair (p, q) of minorant.py.
# Quadratic part:  sum_A (p E_1|P_A B|^2 - E_0|P_A B|^2/2)/d_A |P_A y|^2.   Cubic part: the tensor T' = sum_pat (q e_1 - e_0/6) 1_pat, bounded
# as in the paper by its projected norms.  Quartic part: E_0 only, graph sums as in part3.py.
import itertools, math
from fractions import Fraction as Fr
import numpy as np
from part3 import *
import combi


def cubic_gram_sliced(n):
    """Gamma^(k)_{pq} as in combi.cubic_gram, from the slice e1 = {0,1} (S_n-invariance): Gamma = N sum_{e2,e3}.  Exact integers."""
    pairs = list(itertools.combinations(range(n), 2))
    N = len(pairs)
    inc = np.zeros((N, n), dtype=np.int64)
    for i, (a, b) in enumerate(pairs):
        inc[i, a] = inc[i, b] = 1
    FF = inc @ inc.T                                  # intersection sizes
    D = n * (n - 1) * (n - 2)
    PL = n * (n - 1) * FF - 4 * (n - 1)
    PE = D * np.eye(N, dtype=np.int64) - 2 * (n - 2) - PL
    P = {'E': PE, 'L': PL}
    pi = {p: i for i, p in enumerate(PAT6)}
    rels = [np.nonzero(FF[0] == k)[0] for k in (2, 1, 0)]

    def codes(f):
        """pattern index of (f, e2, e3) for all e2, e3, from the pairwise intersections and the triple intersection"""
        a = FF[f][:, None]
        b = FF[f][None, :]
        t = (inc * inc[f]) @ inc.T
        s = np.sort(np.stack(np.broadcast_arrays(a, b, FF)), axis=0)
        key = s[2] * 27 + s[1] * 9 + s[0] * 3 + t
        out = np.full((N, N), -1, dtype=np.int8)
        for (c2, c1, c0, tt), p in {(2, 2, 2, 2): (3, 3), (2, 1, 1, 1): (3, 2, 1), (2, 0, 0, 0): (2, 2, 1, 1), (1, 1, 1, 1): (3, 1, 1, 1),
                                    (1, 1, 1, 0): (2, 2, 2), (1, 1, 0, 0): (2, 2, 1, 1), (1, 0, 0, 0): (2, 1, 1, 1, 1), (0, 0, 0, 0): (1,) * 6}.items():
            out[key == c2 * 27 + c1 * 9 + c0 * 3 + tt] = pi[p]
        assert (out >= 0).all()
        return out
    m = len(PAT6)
    S = np.zeros((3, m, N, N), dtype=np.int64)
    for r, idx in enumerate(rels):
        for f in idx:
            c = codes(f)
            for q in range(m):
                S[r, q] += (c == q)
    c0 = codes(0)

    def exact_sum(t):
        return int((t >> 32).sum()) * 2 ** 32 + int((t & 0xffffffff).sum())
    gram = []
    for k in range(4):
        sl = 'E' * (3 - k) + 'L' * k
        G = [[None] * m for _ in range(m)]
        w = [int(P[sl[0]][0, idx[0]]) if len(idx) else 0 for idx in rels]
        assert all((P[sl[0]][0, idx] == w[r]).all() for r, idx in enumerate(rels))
        for q in range(m):
            t = sum(w[r] * S[r, q] for r in range(3))
            t = (P[sl[1]] @ t) @ P[sl[2]]
            assert np.abs(t).max() < 2 ** 62
            for p in range(m):
                G[p][q] = Fr(N * exact_sum(t[c0 == p]), D ** 3)
        gram.append(G)
    return gram


class TablesB(Tables):
    def __init__(self, n):
        self.n = n
        self.graph, _ = combi.graph_table()
        self.pf = combi.pair_forms(n)
        gram = cubic_gram_sliced(n)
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


class SamplerB(Sampler):
    """derived functions: E_1|P_A B|^2/d_A, E_0|P_A B|^2/d_A (A = E, L); for k = 0..3 the forms <T1,T1>, <T1,T0>, <T0,T0> of the projected
    cubic tensors T_j = sum e_{j,pat} 1_pat; kappa_sigma(E_0)"""

    def derived(self, m0, m1):
        T = self.T
        F0, F1 = m0[0], m1[0]
        e0 = [x / F0 for x in m0]
        e1 = [x / F1 for x in m1]
        out = []
        for A, d in (('E', T.dE), ('L', T.dL)):
            for e in (e1, e0):
                out.append(sum((c * x for c, x in zip(T.q2[A], e[1:4])), arb(0)) / d)
        a, b = e1[4:11], e0[4:11]
        for k in range(4):
            G = T.gram[k]
            ga = [sum((G[p][u] * a[u] for u in range(7)), arb(0)) for p in range(7)]
            gb = [sum((G[p][u] * b[u] for u in range(7)), arb(0)) for p in range(7)]
            out.append(sum((a[p] * ga[p] for p in range(7)), arb(0)))
            out.append(sum((b[p] * ga[p] for p in range(7)), arb(0)))
            out.append(sum((b[p] * gb[p] for p in range(7)), arb(0)))
        e8 = e0[11:]
        for d in T.degs:
            out.append(sum((e8[i] * c for i, c in T.kap[d]), arb(0)))
        for A in 'EL':
            out.append(sum((c * x for c, x in zip(T.q4[A], e8)), arb(0)))
        return out, F0

    def absbounds(self, b0, b1):
        T = self.T
        out = []
        for A, d in (('E', T.dE), ('L', T.dL)):
            for b in (b1, b0):
                out.append(sum((abs(c) * x for c, x in zip(T.q2[A], b[1:4])), arb(0)) / d)
        a, b = b1[4:11], b0[4:11]
        for k in range(4):
            G = T.gram[k]
            for x, y in ((a, a), (a, b), (b, b)):
                out.append(sum((abs(G[p][u]) * x[p] * y[u] for p in range(7) for u in range(7)), arb(0)))
        b8 = b0[11:]
        for d in T.degs:
            out.append(sum((b8[i] * abs(c) for i, c in T.kap[d]), arb(0)))
        for A in 'EL':
            out.append(sum((abs(c) * x for c, x in zip(T.q4[A], b8)), arb(0)))
        return out

    def bounds(self, j, block=16):
        block = max(1, min(block, 2 * (13 * self.Nm // 3200 - self.q)))
        blk = j // block
        if blk in self.Bs:
            return self.Bs[blk]
        n = self.n
        lo, hi = blk * block - self.q, (blk + 1) * block + self.q
        mc = self.fac * fmpq(lo + hi, 2 * self.Nm)
        P1a = PAT0 + PAT4 + PAT6 + [(1, 1)]
        c0, c1, _ = moments(n, mc, 1 - mc, [()], [()])
        N = n * (n - 1) // 2
        start = getattr(self, 'rho_index', 0)
        for ir in list(range(max(0, start - 1), len(RHOSB))):       # start near the radius that worked for the previous block
            rho = RHOSB[ir]
            rad = rho + self.fac * fmpq(hi - lo, 2 * self.Nm)
            if not 1 - (mc + rad) + (mc + rad) / n > 0:
                continue
            p0, _, pa = moments(n, mc + rad, 1 - mc - rad, PALL0, [], P1a)
            _, _, ma = moments(n, mc - rad, 1 - mc + rad, [()], [], P1a)
            den0 = 2 * c0[0] - p0[0]
            den1 = c1[0] - arb(rad) * N * (pa[-1] + ma[-1])
            if den0 > c0[0] / 5 and den1 > c1[0] / 5:
                self.rho_index = ir
                break
        else:
            raise AssertionError("analyticity radius")
        b0 = [(x / den0).upper() for x in p0]
        b1 = [((x + y) / den1).upper() for x, y in zip(pa, ma)]
        self.Bs[blk] = ([x.upper() for x in self.absbounds(b0, b1)], rho)
        return self.Bs[blk]

    def cell(self, j):
        q = self.q
        samp = [self.value(j + k) for k in range(-q + 1, q + 1)]
        B, rho = self.bounds(j)
        wr = arb(self.fac * fmpq(1, self.Nm) / rho)
        out = [cell_range([s[0][i] for s in samp], q, B[i], wr) for i in range(len(B))]
        T = self.T
        return dict(Q={'E': (out[0], out[1]), 'L': (out[2], out[3])}, C=[out[4 + 3 * k:7 + 3 * k] for k in range(4)],
                    kap=dict(zip(T.degs, out[16:])), q4E=out[-2], q4L=out[-1], F0=self.value(j)[1].lower())


RHOSB = [fmpq(1, k) for k in (60, 80, 100, 130, 170, 220, 300, 400, 550, 750, 1000)]


def check_cell(T, cell, chis, R, C4, pairs, fpairs):
    """for every chi interval the best verified lower bound of (lead - R C3 - R^2 C4); returns list of (rel, lhs_lower, lead, C3, index of pair)"""
    n = T.n
    fq = {A: (float(cell['Q'][A][0].mid()), float(cell['Q'][A][1].mid())) for A in 'EL'}
    fC = [[float(x.mid()) for x in c] for c in cell['C']]
    dd = [T.dE, T.dE, T.dE, T.dL]
    # float: theta_k(q) for all pairs
    P = np.array([x[0] for x in fpairs])
    Qv = np.array([x[1] for x in fpairs])
    th = [np.sqrt(np.maximum(Qv ** 2 * fC[k][0] - Qv / 3 * fC[k][1] + fC[k][2] / 36, 0) / dd[k]) for k in range(4)]
    aE = P * fq['E'][0] - fq['E'][1] / 2
    aL = P * fq['L'][0] - fq['L'][1] / 2
    rig = {}

    def rigorous(i):
        if i not in rig:
            p, q = pairs[i]
            p, q = arb(p), arb(q)
            t = []
            for k in range(4):
                c = cell['C'][k]
                v = (q * q * c[0] - q / 3 * c[1] + c[2] / 36).upper()
                t.append((max(v, arb(0)) / dd[k]).sqrt().upper())
            rig[i] = (p * cell['Q']['E'][0] - cell['Q']['E'][1] / 2, p * cell['Q']['L'][0] - cell['Q']['L'][1] / 2, t)
        return rig[i]
    res = []
    for m, (x, y, x2, y2, cb, co) in enumerate(chis):
        c = float(y)
        cc = float(cb)
        r = float(R[co])
        f = aE * (1 - c * c) + aL * c * c - r * (th[0] * cc ** 3 + 3 * th[1] * cc ** 2 * c + 3 * th[2] * cc * c * c + th[3] * c ** 3)
        i = int(np.argmax(f))
        a, b, t = rigorous(i)
        lead = min((a * (1 - z) + b * z).lower() for z in (x2, y2))
        C3 = (t[0] * cb ** 3 + 3 * t[1] * cb ** 2 * y + 3 * t[2] * cb * y ** 2 + t[3] * y ** 3).upper()
        lhs = (lead - R[co] * C3 - R[co] ** 2 * C4[m]).lower()
        # reference scale: the old leading term D W^2/2
        a0 = (cell['Q']['E'][0] - cell['Q']['E'][1]) / 2
        b0 = (cell['Q']['L'][0] - cell['Q']['L'][1]) / 2
        old = max((a0 * (1 - z) + b0 * z).upper() for z in (x2, y2))
        res.append((lhs, float(lhs / old), float(lead), float(C3), i))
    return res


class BandB(Band):
    """numerators at s_+ with their own precision (the moments near t = 1 are tiny against the bound of the integrand): raised until narrow"""

    def __init__(self, T, sp, nodes=None):
        import core
        old, oldZ = ctx.prec, core.ZDEF[0]
        try:
            for prec, Z in ((192, 13), (256, 15.5), (320, 18), (400, 21)):
                ctx.prec = prec
                core.set_Z(Z)
                super().__init__(T, sp, nodes)
                self.width = max(float(x.rad() / abs(x.mid())) for x in self.kap.values())
                if self.width < 1e-7:
                    return
            raise AssertionError("band numerators too wide")
        finally:
            ctx.prec = old
            core.set_Z(oldZ)


class SamplerC(SamplerB):
    """Like SamplerB, but every derived function is f = F/D with D = M_1(0)^a M_0(0)^b: F and D are interpolated separately (their Cauchy
    bounds need no lower bound of a normalising integral on a complex disc), and divided on the real cell."""

    def kinds(self):
        r = [(1, 0), (0, 1), (1, 0), (0, 1)]
        for k in range(4):
            r += [(2, 0), (1, 1), (0, 2)]
        return r + [(0, 1)] * (len(self.T.degs) + 2)

    def value(self, j):
        if j not in self.val:
            mu = self.fac * fmpq(j, self.Nm)
            m0, m1, _ = moments(self.n, mu, 1 - mu, PALL0, PALL1)
            self.val[j] = self.derived(m0, m1) + (m1[0],)
        return self.val[j]

    def bounds(self, j, block=16):
        blk = j // block
        if blk in self.Bs:
            return self.Bs[blk]
        n = self.n
        lo, hi = blk * block - self.q, (blk + 1) * block + self.q
        mc = self.fac * fmpq(lo + hi, 2 * self.Nm)
        half = self.fac * fmpq(hi - lo, 2 * self.Nm)
        room = self.fac - mc - half                         # the moments are finite for mu < n/(n-1)
        assert room > 0
        rho = fmpq(1, 40)
        while rho > room / 2:
            rho = rho * fmpq(3, 4)
        rad = rho + half
        P1a = PAT0 + PAT4 + PAT6
        c0, c1, _ = moments(n, mc, 1 - mc, [()], [()])
        p0, _, pa = moments(n, mc + rad, 1 - mc - rad, PALL0, [], P1a)
        _, _, ma = moments(n, mc - rad, 1 - mc + rad, [()], [], P1a)
        b0 = [(x / c0[0]).upper() for x in p0]
        b1 = [((x + y) / c1[0]).upper() for x, y in zip(pa, ma)]
        self.Bs[blk] = ([x.upper() for x in self.absbounds(b0, b1)], rho, c0[0], c1[0], b0[0], b1[0])
        return self.Bs[blk]

    def cell(self, j):
        q = self.q
        samp = [self.value(j + k) for k in range(-q + 1, q + 1)]
        B, rho, C0, C1, B0, B1 = self.bounds(j)
        wr = arb(self.fac * fmpq(1, self.Nm) / rho)
        F0, F1 = self.value(j)[1], self.value(j)[2]
        r0, r1 = C0 / F0, C1 / F1                            # change of normalisation block centre -> node j
        d0 = [s[1] / F0 for s in samp]
        d1 = [s[2] / F1 for s in samp]
        Dk = {}
        for ab in set(self.kinds()):
            a, b = ab
            v = [x ** a * y ** b for x, y in zip(d1, d0)]
            co = poly_coeffs(v, q)
            rem = remainder(q, (B1 * r1) ** a * (B0 * r0) ** b, wr)
            low = co[0].lower() - rem
            for k in range(1, 2 * q):
                low = low - co[k].abs_upper() * arb(fmpq(1, 2 ** k))
            assert low > 0
            Dk[ab] = (v, co, rem, low.lower())
        out = []
        for i, (a, b) in enumerate(self.kinds()):
            v, dc, remD, low = Dk[(a, b)]
            fc = poly_coeffs([s[0][i] * x for s, x in zip(samp, v)], q)
            remF = remainder(q, B[i] * r1 ** a * r0 ** b, wr)
            out.append(quot_range(fc, dc, remF, remD, low, q))
        T = self.T
        return dict(Q={'E': (out[0], out[1]), 'L': (out[2], out[3])}, C=[out[4 + 3 * k:7 + 3 * k] for k in range(4)],
                    kap=dict(zip(T.degs, out[16:])), q4E=out[-2], q4L=out[-1], F0=F0.lower())




LEVELS = ((128, 11), (160, 12), (192, 13), (256, 15.5), (320, 18), (400, 21))      # (precision, truncation of the trapezoidal sum)
LEVEL = {}
NODES_C = [Fr(k, 20) for k in range(17)] + [Fr(9, 10), Fr(1)]


class GroupNum:
    """numerators of the remainder for a group of s_M cells: weights exp(-((1-t) xi^T G_M xi + t lam S^2)/2) at mu = mu_hi (upper end of
    the group; the weight increases with mu on the orthant) and lam <= 1 - s_T for all admissible s_T.  Precision raised until narrow."""

    def __init__(self, T, mu_hi, lam, nodes=NODES_C):
        import core
        n = T.n
        om = hat_weights(nodes)
        self.om0 = F2A(om[0])
        old, oldZ = ctx.prec, core.ZDEF[0]
        tot = [arb(0)] * len(PAT8)
        try:
            for t, w in list(zip(nodes, om))[1:]:
                tq = fmpq(int(t.numerator), int(t.denominator))
                if t == 1:
                    m0 = dirichlet_moments(n, arb(lam), PAT8)
                else:
                    m2, a2 = (1 - tq) * mu_hi, (1 - tq) * (1 - mu_hi) + tq * lam
                    # start at the level that sufficed last time (every 12th call one level lower)
                    last, cnt = LEVEL.get((n, t), (0, 0))
                    for lv in range(max(0, last - (1 if cnt % 12 == 11 else 0)), len(LEVELS)):
                        prec, Z = LEVELS[lv]
                        ctx.prec = prec
                        core.set_Z(Z)
                        m0, _, _ = moments(n, m2, a2, PAT8)
                        if max(float(x.rad() / abs(x.mid())) for x in m0) < 1e-10:
                            LEVEL[(n, t)] = (lv, cnt + 1)
                            break
                    else:
                        raise AssertionError("numerators too wide")
                wa = F2A(w)
                tot = [x + wa * y for x, y in zip(tot, m0)]
        finally:
            ctx.prec = old
            core.set_Z(oldZ)
        self.kap = {d: sum((tot[i] * c for i, c in T.kap[d]), arb(0)) for d in T.degs}
        if hasattr(T, 'q4'):
            self.q4 = {A: sum((c * x for c, x in zip(T.q4[A], tot)), arb(0)) for A in 'EL'}


def hat_weights2(nodes):
    """omega'_k = int_0^1 (1-t) hat_k(t) dt, exact"""
    def I(a, b, l0, l1):
        p = [l0, l1 - l0, -l1]                      # (1-t)(l0 + l1 t)
        return sum(x * (b ** (i + 1) - a ** (i + 1)) / (i + 1) for i, x in enumerate(p))
    w = [Fr(0)] * len(nodes)
    for k in range(len(nodes) - 1):
        a, b = nodes[k], nodes[k + 1]
        w[k] += I(a, b, b / (b - a), Fr(-1) / (b - a))
        w[k + 1] += I(a, b, -a / (b - a), Fr(1) / (b - a))
    assert sum(w) == Fr(1, 2)
    return w


class GroupNum2:
    """numerators of the SECOND-order remainder on S_0 for a group of cells: sum_{k>=1} omega'_k int |P_A B|^2 w_k, same weights as GroupNum"""

    def __init__(self, T, mu_hi, lam, nodes=NODES_C):
        import core
        n = T.n
        om = hat_weights2(nodes)
        self.om0 = F2A(om[0])
        old, oldZ = ctx.prec, core.ZDEF[0]
        tot = [arb(0)] * len(PAT4)
        try:
            for t, w in list(zip(nodes, om))[1:]:
                tq = fmpq(int(t.numerator), int(t.denominator))
                if t == 1:
                    m0 = dirichlet_moments(n, arb(lam), PAT4)
                else:
                    m2, a2 = (1 - tq) * mu_hi, (1 - tq) * (1 - mu_hi) + tq * lam
                    for prec, Z in ((128, 11), (160, 12), (192, 13), (256, 15.5), (320, 18), (400, 21)):
                        ctx.prec = prec
                        core.set_Z(Z)
                        m0, _, _ = moments(n, m2, a2, PAT4)
                        if max(float(x.rad() / abs(x.mid())) for x in m0) < 1e-10:
                            break
                    else:
                        raise AssertionError("numerators too wide")
                wa = F2A(w)
                tot = [x + wa * y for x, y in zip(tot, m0)]
        finally:
            ctx.prec = old
            core.set_Z(oldZ)
        self.num = {A: (sum((c * x for c, x in zip(T.q2[A], tot)), arb(0)) / (T.dE if A == 'E' else T.dL)) for A in 'EL'}

    def J(self, cell):
        """upper bounds of J_E, J_L on the cell (cell['Q'][A][1] = E_0|P_A B|^2/d_A)"""
        return {A: (self.om0 * cell['Q'][A][1] + self.num[A] / cell['F0']).upper() for A in 'EL'}


def check_cell2(T, cell, chis, R, J, pairs, fpairs):
    """second-order version: for every chi interval the best verified lower bound of p Q1(chi) - J(chi) - R q |T1|(chi)"""
    dd = [T.dE, T.dE, T.dE, T.dL]
    fth = [math.sqrt(max(float(cell['C'][k][0].mid()), 0) / dd[k]) for k in range(4)]
    th = [(max(cell['C'][k][0].upper(), arb(0)) / dd[k]).sqrt().upper() for k in range(4)]
    q1 = {A: cell['Q'][A][0].lower() for A in 'EL'}
    f1 = {A: float(q1[A]) for A in 'EL'}
    P = np.array([x[0] for x in fpairs])
    Qv = np.array([x[1] for x in fpairs])
    a0 = (cell['Q']['E'][0] - cell['Q']['E'][1]) / 2
    b0 = (cell['Q']['L'][0] - cell['Q']['L'][1]) / 2
    res = []
    for m, (x, y, x2, y2, cb, co) in enumerate(chis):
        c, cc, r = float(y), float(cb), float(R[co])
        S1 = fth[0] * cc ** 3 + 3 * fth[1] * cc ** 2 * c + 3 * fth[2] * cc * c * c + fth[3] * c ** 3
        f = P * (f1['E'] * (1 - c * c) + f1['L'] * c * c) - r * Qv * S1
        i = int(np.argmax(f))
        p, q = arb(pairs[i][0]), arb(pairs[i][1])
        C3 = (q * (th[0] * cb ** 3 + 3 * th[1] * cb ** 2 * y + 3 * th[2] * cb * y ** 2 + th[3] * y ** 3)).upper()
        lead = min(((p * q1['E'] - J['E']) * (1 - z) + (p * q1['L'] - J['L']) * z).lower() for z in (x2, y2))
        lhs = (lead - R[co] * C3).lower()
        old = max((a0 * (1 - z) + b0 * z).upper() for z in (x2, y2))
        res.append((lhs, float(lhs / old), float(lead), float(C3), i))
    return res


NODES_2 = [Fr(0), Fr(1, 20), Fr(1, 10), Fr(3, 20), Fr(1, 5), Fr(3, 10), Fr(2, 5), Fr(1, 2), Fr(3, 5), Fr(7, 10), Fr(4, 5), Fr(9, 10), Fr(1)]


class GroupNumII:
    """numerators with choice (ii):  U = (eps/2)(A |xi - S 1/n|^2 + tau S^2), eps >= R(chi) on [chi_a, chi_b],
    A >= sqrt(2(n-2)/(n-1)) sqrt(1-(n-2)chi^2/n) + (n-2)chi^2/(n^2 tau).  Weight at t: m2 = mu - t eps A, a2 = 1 - mu + t eps (A/n - tau), mu = mu_hi."""

    def __init__(self, T, mu_hi, eps_ball, chi_a, chi_b, tau, nodes=NODES_2):
        import core
        from case2 import up_q
        n = T.n
        eps = up_q(eps_ball)
        xa, xb = arb(chi_a), arb(chi_b)
        A = up_q(arb(fmpq(2 * (n - 2), n - 1)).sqrt() * (1 - (n - 2) * xa * xa / n).sqrt() + (n - 2) * xb * xb / (n * n * arb(tau)))
        self.ok = False
        om = hat_weights(nodes)
        self.om0 = F2A(om[0])
        par = []
        for t in nodes[1:]:
            tq = fmpq(int(t.numerator), int(t.denominator))
            m2, a2 = mu_hi - tq * eps * A, 1 - mu_hi + tq * eps * (A / n - tau)
            if m2 <= fmpq(1, 60) or a2 + m2 / n <= fmpq(1, 500) or (a2 < 0 and n * (-a2) >= m2 * fmpq(9, 10)):
                return
            par.append((m2, a2))
        old, oldZ = ctx.prec, core.ZDEF[0]
        tot = [arb(0)] * len(PAT8)
        try:
            for (m2, a2), w in zip(par, om[1:]):
                for prec, Z in ((128, 11), (160, 12), (192, 13), (256, 15.5), (320, 18), (400, 21)):
                    ctx.prec = prec
                    core.set_Z(Z)
                    m0, _, _ = moments(n, m2, a2, PAT8)
                    if max(float(x.rad() / abs(x.mid())) for x in m0) < 1e-10:
                        break
                else:
                    raise AssertionError("numerators too wide")
                wa = F2A(w)
                tot = [x + wa * y for x, y in zip(tot, m0)]
        finally:
            ctx.prec = old
            core.set_Z(oldZ)
        self.kap = {d: sum((tot[i] * c for i, c in T.kap[d]), arb(0)) for d in T.degs}
        self.ok = True


class Mink:
    """Minkowski split of the graph-sum quartic bound (option --mink, not used in the runs of the paper)"""

    def __init__(self, T):
        n = T.n
        self.T = T
        # exact A_sigma, B_sigma with hom_sigma(Y_L(z)) = A p2^2 + B p4 for sum z = 0, from two vectors z; checked on a third
        def hz(z):
            z = np.array(z, dtype=object)
            one = np.array([1] * n, dtype=object)
            Y = np.outer(z, one) + np.outer(one, z)
            for i in range(n):
                Y[i, i] = 0
            return combi.homs(Y), int((z * z).sum()), int((z ** 4).sum())
        z1 = [1, -1] + [0] * (n - 2)
        z2 = [2, -1, -1] + [0] * (n - 3)
        z3 = [3, 1, -2, -2] + [0] * (n - 4)
        z4 = [1] * (n - 1) + [-(n - 1)]
        (h1, a1, b1), (h2, a2, b2) = hz(z1), hz(z2)
        (h3, a3, b3), (h4, a4, b4) = hz(z3), hz(z4)
        # z1: p2 = 2, p4 = 2; z2: p2 = 6, p4 = 18 -> determinant p2^2 p4' - p2'^2 p4
        det = Fr(a1 * a1 * b2 - a2 * a2 * b1)
        if det == 0:
            (h2, a2, b2) = (h4, a4, b4)
            det = Fr(a1 * a1 * b2 - a2 * a2 * b1)
        self.AB = {}
        for name in ORDER:
            u, v = Fr(int(h1[name])), Fr(int(h2[name]))
            A = (u * b2 - v * b1) / det
            Bb = (a1 * a1 * v - a2 * a2 * u) / det
            assert A * a3 * a3 + Bb * b3 == int(h3[name]) and A * a4 * a4 + Bb * b4 == int(h4[name]), name
            self.AB[name] = (A, Bb)
        p2 = Fr(1, n - 2)
        self.ends = []
        for r in (Fr(1, n), Fr(n * n - 3 * n + 3, n * (n - 1))):
            p4 = p2 * p2 * r
            self.ends.append({name: F2A(A * p2 * p2 + Bb * p4) for name, (A, Bb) in self.AB.items()})
        g, dl, f = Fr(n - 3, n - 1), Fr(2 * (n - 2), 2 * n - 3), Fr(n - 2, n - 1)
        self.supE = {'K2^4': F2A(2 * g), 'P3(2,2)': F2A(2 * dl), 'K3(2,1,1)': F2A(f), 'C4': F2A(4 * f * f * (1 + Fr(1, (n - 2) ** 3))), 'K2^2+K2^2': arb(4)}

    def c4(self, cell, band, chis):
        T = self.T
        K = {d: band.om0 * cell['kap'][d] + band.kap[d] / cell['F0'] for d in T.degs}
        cL = max(sum((K[d] * N * h[name] for name, N, d in T.types), arb(0)).upper() for h in self.ends)
        cE = arb(0)
        for name, N, d in T.types:
            if name in self.supE:
                s = self.supE[name]
                if name == 'K3(2,1,1)':
                    v = (K[d].abs_upper() * N * s).upper()          # two-sided range
                else:
                    v = max((K[d] * N * s).upper(), arb(0))         # hom >= 0
                cE = cE + v
        a, b = (cE.upper() / 16).root(4), (max(cL, arb(0)) / 16).root(4)
        return [((a * cb + b * ch) ** 4).upper() for (_, ch, _, _, cb, _) in chis]
