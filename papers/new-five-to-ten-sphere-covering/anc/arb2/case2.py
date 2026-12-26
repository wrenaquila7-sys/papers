# case2.py - choice (ii) of the majorant U in Lemma 11 of the paper:  U = (eps'/2)(A |xi - S 1/n|^2 + tau S^2),
#   A >= sqrt(2(n-2)/(n-1)) sqrt(1 - (n-2)chi^2/n) + (n-2)chi^2/(n^2 tau),  eps' >= eps.
# The weight exp(-xi^T G_M xi/2 + t U) is the regular weight with m2 = mu - t eps' A, a2 = 1 - mu + t eps'(A/n - tau), taken at mu_+ = n s_+/(n-1).
import math
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
from core import *
from part3 import F2A, hat_weights, PAT8, c4_graph, c4_paper


def up_q(x, bits=24):
    """rational upper bound of a ball"""
    u = x.upper()
    f = float(u)
    k = int(math.floor(f * 2 ** bits)) + 2
    q = fmpq(k, 2 ** bits)
    assert arb(q) >= u
    return q


def wide_moments(n, m2, a2):
    """PAT8 moments with the precision raised until the balls are narrow"""
    import core
    old, oldZ = ctx.prec, core.ZDEF[0]
    try:
        for prec, Z in ((160, 12), (192, 13), (256, 15.5), (320, 18), (400, 21)):
            ctx.prec = prec
            core.set_Z(Z)
            m0, _, _ = moments(n, m2, a2, PAT8)
            if max(float(x.rad() / abs(x.mid())) for x in m0) < 1e-9:
                return m0
        raise AssertionError("moments too wide")
    finally:
        ctx.prec = old
        core.set_Z(oldZ)


class NodeSet:
    pass


class Case2:
    def __init__(self, T, sp, R, nchi, taus=(fmpq(1, 100), fmpq(1, 30), fmpq(1, 10), fmpq(1, 4)),
                 nodes=(Fr(0), Fr(1, 8), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1)), group=2):
        n = T.n
        self.T, self.group = T, group
        om = hat_weights(list(nodes))
        mu = fmpq(n, n - 1) * sp
        self.sets = []
        for g in range(0, nchi, group):
            eps = up_q(max(R[g:g + group]))
            xa, xb = arb(fmpq(g, nchi)), arb(fmpq(g + group, nchi))
            opts = []
            for tau in taus:
                A = (arb(fmpq(2 * (n - 2), n - 1))).sqrt() * (1 - (n - 2) * xa * xa / n).sqrt() + (n - 2) * xb * xb / (n * n * arb(tau))
                Aq = up_q(A)
                par = []
                for t in nodes[1:]:
                    tq = fmpq(int(t.numerator), int(t.denominator))
                    m2 = mu - tq * eps * Aq
                    a2 = 1 - mu + tq * eps * (Aq / n - tau)
                    par.append((m2, a2))
                if any(m2 <= fmpq(1, 50) or a2 + m2 / n <= fmpq(1, 200) for m2, a2 in par):
                    continue
                tot = [arb(0)] * len(PAT8)
                for (m2, a2), w in zip(par, om[1:]):
                    m0 = wide_moments(n, m2, a2)
                    wa = F2A(w)
                    tot = [x + wa * y for x, y in zip(tot, m0)]
                s = NodeSet()
                s.om0 = F2A(om[0])
                s.kap = {d: sum((tot[i] * c for i, c in T.kap[d]), arb(0)) for d in T.degs}
                s.q4 = {X: sum((c * x for c, x in zip(T.q4[X], tot)), arb(0)) for X in 'EL'}
                s.tau = tau
                opts.append(s)
            self.sets.append(opts)

    def c4(self, cell, chis, kind='paper', ranges=None):
        """best bound over tau on each chi interval (inf when no tau is admissible)"""
        res = []
        for i, ch in enumerate(chis):
            best = arb(1e30)
            for s in self.sets[ch[5] // self.group]:
                v = c4_paper(self.T, cell, s, [ch])[0] if kind == 'paper' else c4_graph(self.T, cell, s, [ranges[i]])[0]
                if v < best:
                    best = v
            res.append(best)
        return res
