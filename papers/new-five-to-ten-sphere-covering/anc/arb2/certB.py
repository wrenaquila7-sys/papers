# certB.py - the certificate with the remainder on S_1 kept (part3b.py).   python -I -B certB.py n s_lo s_hi [options]
import sys, os, time, json, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math
from flint import arb, fmpq, ctx
from core import *
from part2 import run_part2
from part3b import *
import minorant
from case2 import Case2
from fractions import Fraction as Fr
TAUS = (fmpq(1, 200), fmpq(1, 100), fmpq(1, 30), fmpq(1, 10), fmpq(1, 4))
NODES2 = tuple(Fr(k, 8) for k in range(9))


def fq(s):
    a = s.split('/')
    if len(a) == 2:
        return fmpq(int(a[0]), int(a[1]))
    if '.' in s:
        x, y = s.split('.')
        return fmpq(int(x + y), 10 ** len(y))
    return fmpq(int(s))


def psi_star(n, s):
    mu = fmpq(n, n - 1) * s
    m0, m1, _ = moments(n, mu, 1 - mu, [()], [()])
    return n + m1[0] / m0[0]


def part1(n, s_hi, partial):
    v = psi_star(n, 1 - fmpq(1, n))
    assert v.overlaps(arb(2 * n)) and v.rad() < 1e-15
    gap = None
    for k in range(2, n):
        d = n + k - psi_star(n, 1 - fmpq(k, n * n))
        assert d > 0
        gap = d if gap is None or d.lower() < gap.lower() else gap
    ct = lambda s: (1 - fmpq(n, n - 1) * s) / (1 + (n - 2) * (1 - fmpq(n, n - 1) * s))
    assert ct(fmpq(5, 12)) < fmpq(3, 10) and ct(s_hi) > fmpq(-1, 2) and 1 + (n - 2) * (1 - fmpq(n, n - 1) * s_hi) > 0
    p = psi_star(n, s_hi)
    print(" Part 1: Psi_*(1-1/n) = 2n; min_{1<k<n} (n + k - Psi_*(1-k/n^2)) >= %.6f; cos theta in (%.4f, %.4f); Psi_*(s_hi) = %s, 2n+1 = %d"
          % (float(gap.lower()), float(arb(ct(s_hi))), float(arb(ct(fmpq(5, 12)))), p.str(12), 2 * n + 1), flush=True)
    top = s_hi >= 1 - fmpq(1, n) or p < 2 * n + 1
    if not partial:
        assert top, "s_hi too small: neither 1-1/n nor Psi_* < 2n+1 reached"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int)
    ap.add_argument('s_lo')
    ap.add_argument('s_hi')
    ap.add_argument('--width', default='1/50')
    ap.add_argument('--split', default=None, help='from this s on use --width2 and --group2')
    ap.add_argument('--width2', default='1/200')
    ap.add_argument('--group2', type=int, default=4)
    ap.add_argument('--nm', type=int, default=3200)
    ap.add_argument('--sub', type=int, default=2)
    ap.add_argument('--ns', type=int, default=4000)
    ap.add_argument('--M', type=int, default=4000)
    ap.add_argument('--nchi', type=int, default=40)
    ap.add_argument('--chisel', type=float, default=0.2)
    ap.add_argument('--refden', type=int, default=400)
    ap.add_argument("--pairs", type=int, default=48)
    ap.add_argument("--q", type=int, default=4)
    ap.add_argument('--group', type=int, default=0, help='numerators per group of this many s_M cells (0: per band at mu_+, as in the paper)')
    ap.add_argument('--tensor', action='store_true', help='quartic remainder by the tensor bound of the paper only (no graph sums)')
    ap.add_argument('--mink', action='store_true', help='also the Minkowski split of the graph-sum quartic (exact L part)')
    ap.add_argument('--demand', type=float, default=None, help='use choice (ii) for the graph sums on chi intervals whose margin is below this value (needs --group)')
    ap.add_argument('--second', action='store_true', help='also the second-order remainder on S_0 (needs --group)')
    ap.add_argument('--only2', action='store_true', help='ONLY the second-order remainder on S_0 (no graph sums at all)')
    ap.add_argument('--case2', action='store_true', help='also choice (ii) of Lemma 11 (graph sums)')
    ap.add_argument('--old', action='store_true', help='only the pair (1/2, 1/6): the old inequality')
    ap.add_argument('--prec', type=int, default=192)
    ap.add_argument('--Z', type=float, default=13)
    ap.add_argument('--soft', action='store_true')
    ap.add_argument('--partial', action='store_true')
    a = ap.parse_args()
    n = a.n
    import core
    ctx.prec = a.prec
    core.set_Z(a.Z)
    t0 = time.time()
    slo, shi, w = fq(a.s_lo), fq(a.s_hi), fq(a.width)
    print("certificate B: n = %d (sphere S^%d), s in [%s, %s], bands %s, s_M cells 1/%d, chi %d x %d, s cells 1/%d, mesh 1/%d, refs 1/%d, prec %d, Z %g, %s"
          % (n, n - 1, slo, shi, w, a.nm, a.nchi, a.sub, a.ns, a.M, a.refden, ctx.prec, a.Z, ('OLD pair only' if a.old else 'S_1 remainder kept') + (', numerators per %d cells' % a.group + (' (from s = %s: bands %s, numerators per %d cells)' % (a.split, a.width2, a.group2) if a.split else '') if a.group else ', numerators per band') + (', quartic: TENSOR bound of the paper, no graph sums' if a.tensor else ', quartic: graph sums') + (', Minkowski split' if a.mink else '') + (', choice (ii) on demand below %g' % a.demand if a.demand is not None else '') + (', + second-order remainder' if a.second else '') + (', ONLY second-order remainder (no graph sums)' if a.only2 else '')), flush=True)
    part1(n, shi, a.partial)
    if a.old:
        pairs = [(fmpq(1, 2), fmpq(1, 6))]
    else:
        pairs, boxes = minorant.table(a.pairs)
        print(" minorants: %d verified pairs (p, q), %d boxes" % (len(pairs), boxes), flush=True)
    fpairs = [(float(arb(p)), float(arb(q))) for p, q in pairs]
    bands = []
    s = slo
    split = fq(a.split) if a.split else None
    while s < shi:
        if split is not None and s >= split:
            e = min(s + fq(a.width2), shi)
        else:
            e = min(s + w, shi if split is None else min(split, shi))
        bands.append((s, e))
        s = e
    assert bands[0][0] == slo and bands[-1][1] == shi and all(x[1] == y[0] for x, y in zip(bands, bands[1:]))
    print(" Part 2: concentration", flush=True)
    P2 = run_part2(n, bands, M=a.M, Ns=a.ns, refden=a.refden, nchi=a.nchi, chi_sel=a.chisel)
    print(" Part 3: final inequality", flush=True)
    T = TablesB(n)
    print("   tables done [%.0f s]" % (time.time() - t0), flush=True)
    S = SamplerC(T, a.nm, q=a.q)
    chis, ends = chi_grid(a.nchi, a.sub)
    rg = [hom_ranges(n, x, y) for x, y in ends]
    allmin = None
    failed = 0
    dem, ndem = {}, 0
    MK = Mink(T) if a.mink else None
    for P in P2:
        tb = time.time()
        sm, sp = P['sm'], P['sp']
        grp = a.group2 if (split is not None and sm >= split) else a.group
        B = BandB(T, sp) if a.group == 0 else None
        gcur = None
        C2 = Case2(T, sp, P['R'], a.nchi, taus=TAUS, nodes=NODES2) if a.case2 else None
        left = arb(sm) - P['delta']
        jlo = int(math.floor(float(left.lower()) * a.nm - 1e-9))
        assert arb(fmpq(jlo, a.nm)) <= left
        jhi = sp * a.nm
        assert jhi.q == 1
        jhi = int(jhi.p)
        worst = None
        bad = 0
        for j in range(jlo, jhi):
            c = S.cell(j)
            if a.group:
                g0 = j - (j - jlo) % grp
                if g0 != gcur:
                    gcur = g0
                    top = fmpq(min(g0 + grp, jhi), a.nm)
                    # s_T <= min(s_+, s_M + delta_+): rational upper bound of the latter
                    st = min(sp, top + fmpq(int(math.ceil(float(P['delta']) * 10 ** 6)) + 1, 10 ** 6))
                    assert arb(top) + P['delta'] < arb(top + fmpq(int(math.ceil(float(P['delta']) * 10 ** 6)) + 1, 10 ** 6))
                    B = GroupNum(T, fmpq(n, n - 1) * top, 1 - st) if not a.only2 else None
                    B2 = GroupNum2(T, fmpq(n, n - 1) * top, 1 - st) if (a.second or a.only2) else None
            C4 = (c4_paper(T, c, B, chis) if a.tensor else c4_graph(T, c, B, rg)) if not a.only2 else None
            if MK is not None:
                C4 = [min(x, y) for x, y in zip(C4, MK.c4(c, B, chis))]
            if C2 is not None:
                q2 = C2.c4(c, chis, 'graph', rg)
                C4 = [min(x, y) for x, y in zip(C4, q2)]
            first = check_cell(T, c, chis, P['R'], C4, pairs, fpairs) if not a.only2 else None
            if a.group and (a.second or a.only2):
                sec = check_cell2(T, c, chis, P['R'], B2.J(c), pairs, fpairs)
                if first is None:
                    first = sec
                else:
                    first = [x if x[0] >= y[0] else y for x, y in zip(first, sec)]
            if a.demand is not None and a.group:
                weak = sorted({chis[m][5] for m, x in enumerate(first) if x[1] < a.demand})
                for co in weak:
                    for tau in (fmpq(1, 200), fmpq(1, 100), fmpq(1, 40)):
                        key = (g0, co, tau)
                        if key not in dem:
                            for k in [k for k in dem if k[0] != g0]:
                                del dem[k]
                            dem[key] = GroupNumII(T, fmpq(n, n - 1) * top, P['R'][co], fmpq(co, a.nchi), fmpq(co + 1, a.nchi), tau)
                            ndem += 1
                        g2 = dem[key]
                        if not g2.ok:
                            continue
                        idx = [m for m in range(len(chis)) if chis[m][5] == co]
                        c42 = c4_graph(T, c, g2, [rg[m] for m in idx])
                        if MK is not None:
                            c42 = [min(x, y) for x, y in zip(c42, MK.c4(c, g2, [chis[m] for m in idx]))]
                        for m, v in zip(idx, c42):
                            if v < C4[m]:
                                C4[m] = v
                if weak:
                    ms = [m for m in range(len(chis)) if chis[m][5] in weak]
                    red = check_cell(T, c, [chis[m] for m in ms], P['R'], [C4[m] for m in ms], pairs, fpairs)
                    for m, x in zip(ms, red):
                        if x[0] > first[m][0]:
                            first[m] = x
            if C4 is None:
                C4 = [arb(0)] * len(chis)
            for m, (lhs, rel, lead, C3, i) in enumerate(first):
                if not lhs > 0:
                    bad += 1
                    if not a.soft:
                        print("   FAIL: band [%s, %s], s_M cell %d/%d, chi %s: left side >= %.6f" % (sm, sp, j, a.nm, ends[m][0], float(lhs)))
                        raise SystemExit("NOT VERIFIED")
                if worst is None or rel < worst[0]:
                    worst = (rel, m, j, lead, float(P['R'][m // a.sub]), C3, float(C4[m]), pairs[i][1])
        failed += bad
        print("   band [%.4f, %.4f], s_M from %.4f: left side >= %.4f of D W^2/2 (s_M = %.4f, chi in [%.5f, ..], q = %.4f); lead %.5f, R %.4f, C3 %.4f, C4 %.5f%s [%.0f s, band %.0f s]"
              % (float(arb(sm)), float(arb(sp)), jlo / a.nm, worst[0], worst[2] / a.nm, float(arb(ends[worst[1]][0])), float(arb(worst[7])), worst[3], worst[4], worst[5], worst[6],
                 ("; FAILED chi-cells: %d" % bad) if bad else "", time.time() - t0, time.time() - tb), flush=True)
        for k in [k for k in S.val if k < jlo]:
            del S.val[k]
        if allmin is None or worst[0] < allmin[0]:
            allmin = worst
    print(" n = %d: largest R(0) %.4f, largest s - s_M %.4f, smallest margin %.4f of D W^2/2, failing chi-cells %d (%.0f s)"
          % (n, max(float(P['R'][0]) for P in P2), max(float(P['delta']) for P in P2), allmin[0], failed, time.time() - t0))
    print("ALL INEQUALITIES VERIFIED (certificate B) for n = %d, s in [%s, %s]%s" % (n, slo, shi, ' (partial run)' if a.partial else '') if failed == 0 else "NOT ALL VERIFIED")


main()
