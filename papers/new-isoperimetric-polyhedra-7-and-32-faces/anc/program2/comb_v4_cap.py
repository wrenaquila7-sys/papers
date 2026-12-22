"""comb_v4_cap.py -- the parts of the proofs outside the branch and bound:
 (1) enumerate the triangulations of the sphere with 7 vertices (edge-flip search from the bipyramid; the flip graph is connected by
     Wagner's theorem), canonical forms by brute force over S_7;
 (2) the certificate graphs (bipyramid + exact_g1..4): triangulation checks, isomorphism classes, exact coupling admissibility (both darts
     of every edge use one table: odd with sign +1 on both, or general with opposite signs); exact monotonicity is checked at load;
 (3) the bounds sum_T c_T + 2 pi sum_v lam_v against V* = 10 tan(pi/5) (arb); the bipyramid identity exactly;
 (4) the cap bounds: b_7(74.7 deg) > V*, b_32(45.1 deg) > V32, and the bound of the smaller concentric cap at R0 = arccos(5/6) > V32.
"""
import itertools, json
from fractions import Fraction
from flint import arb, ctx
import ivcore as C
import load_certs as L
import consts32

ctx.prec = 128
out = {}


# ---------------- (1) enumeration
def canon(tris, n=7):
    best = None
    for p in itertools.permutations(range(n)):
        f = tuple(sorted(tuple(sorted(p[v] for v in t)) for t in tris))
        if best is None or f < best:
            best = f
    return best


def edges_of(tris):
    E = {}
    for t in tris:
        for i in range(3):
            e = tuple(sorted((t[i], t[(i + 1) % 3])))
            E.setdefault(e, []).append(t)
    return E


def flips(tris):
    E = edges_of(tris)
    res = []
    for (u, v), ts in E.items():
        if len(ts) != 2:
            continue
        a = [x for x in ts[0] if x not in (u, v)][0]
        b = [x for x in ts[1] if x not in (u, v)][0]
        if tuple(sorted((a, b))) in E:
            continue
        new = [t for t in tris if t not in ts] + [tuple(sorted((a, b, u))), tuple(sorted((a, b, v)))]
        res.append([tuple(sorted(t)) for t in new])
    return res


bip = [tuple(sorted((5, i, (i + 1) % 5))) for i in range(5)] + [tuple(sorted((6, i, (i + 1) % 5))) for i in range(5)]
seen = {canon(bip): bip}
frontier = [bip]
while frontier:
    nxt = []
    for t in frontier:
        for f in flips(t):
            c = canon(f)
            if c not in seen:
                seen[c] = f
                nxt.append(f)
    frontier = nxt


def degseq(tris):
    d = {}
    for t in tris:
        for v in t:
            d[v] = d.get(v, 0) + 1
    return tuple(sorted(d.values()))


out['n_triangulations_7'] = len(seen)
out['degree_sequences'] = sorted(str(degseq(t)) for t in seen.values())


# ---------------- (2) certificate graphs
def check_triangulation(tris, n=7):
    E = edges_of([tuple(t) for t in tris])
    ok = all(len(v) == 2 for v in E.values()) and len(tris) == 2 * n - 4 and len(E) == 3 * n - 6
    # vertex links are single cycles
    for v in range(n):
        link = [tuple(x for x in t if x != v) for t in tris if v in t]
        adj = {}
        for a, b in link:
            adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
        if any(len(x) != 2 for x in adj.values()):
            ok = False; continue
        start = next(iter(adj)); prev, cur, cnt = None, start, 0
        while True:
            nx = [x for x in adj[cur] if x != prev][0] if prev is not None else adj[cur][0]
            prev, cur = cur, nx; cnt += 1
            if cur == start:
                break
        ok = ok and cnt == len(adj)
    return ok


classes = {}
classes['bip'] = canon(bip)
graph_res = {}
for g in (1, 2, 3, 4):
    ineqs, d, tabs = L.load_graph(g)
    tris = [tuple(t) for t in d['triangles']]
    r = {'triangulation': check_triangulation(tris), 'degrees_json': d['graph_degrees']}
    deg = {}
    for t in tris:
        for v in t:
            deg[v] = deg.get(v, 0) + 1
    r['degrees_match_json'] = [deg[v] for v in range(7)] == d['graph_degrees']
    classes['g%d' % g] = canon(tris)
    # coupling admissibility, exact
    E = {}
    for ti, t in enumerate(tris):
        for k in range(3):
            e = tuple(sorted((t[(k + 1) % 3], t[(k + 2) % 3])))
            E.setdefault(e, []).append((ti, k, d['terms'][ti][k]))
    adm = True
    bad = []
    for e, darts in E.items():
        if len(darts) != 2:
            adm = False; bad.append((e, 'not 2 darts')); continue
        (t1, k1, a), (t2, k2, b) = darts
        if a['table'] != b['table'] or a['kind'] != b['kind']:
            adm = False; bad.append((e, 'tables differ')); continue
        if a['kind'] == 'odd':
            if not (a['sign'] == 1 and b['sign'] == 1):
                adm = False; bad.append((e, 'odd sign'))
        else:
            if a['sign'] != -b['sign']:
                adm = False; bad.append((e, 'gen signs not opposite'))
    r['coupling_admissible'] = adm
    r['coupling_bad'] = bad
    # monotone in s exactly: asserted in load_graph; odd tables exactly odd by construction (odd_table) and column 0 = 0 asserted
    # V4 bound
    lamsum = sum(Fraction(x, d['lam_den']) for x in d['lam_num'])
    csum = sum(Fraction(x, d['c_den']) for x in d['c_num'])
    r['sum_c_exact_matches_json'] = (str(csum) == d['sum_c']) and (str(lamsum) == d['sum_lam'])
    bound = C.frac_to_arb(csum) + 2 * C.pi() * C.frac_to_arb(lamsum)
    Vstar = 10 * (C.pi() / 5).tan()
    r['bound'] = bound.str(15)
    r['bound_minus_Vstar'] = (bound - Vstar).str(10)
    r['bound_gt_Vstar'] = bool(bound > Vstar)
    graph_res['g%d' % g] = r
out['graphs'] = graph_res
names = list(classes)
out['pairwise_nonisomorphic'] = len(set(classes.values())) == len(classes)
out['cert_graphs_cover_all_triangulations'] = set(classes.values()) == set(seen.keys())
out['cert_degree_sequences'] = {k: str(degseq(list(v))) for k, v in classes.items()}

# bipyramid identity (exact) and the bipyramid coupling structure
lamE, lamP, c0 = L.bip_constants()
bb = 10 * c0 + 2 * C.pi() * (5 * lamE + 2 * lamP) - 10 * (C.pi() / 5).tan()
out['bip_bound_minus_Vstar'] = bb.str(5)
# symbolic: 10 c0 + 2 pi (5 lamE + 2 lamP) = 10 sqrt(5 - 2 sqrt5) + pi (-(2/3)(43 - 11 sqrt5) + 2 (5 (5 - sqrt5)/3 + 2 (3 - sqrt5)))
s5 = Fraction(1)  # coefficient bookkeeping in Q(sqrt5): (a, b) = a + b sqrt5
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sc(c, x): return (c * x[0], c * x[1])
pi_coef = add(sc(Fraction(-2, 3), (Fraction(43), Fraction(-11))), sc(Fraction(2), add(sc(Fraction(5, 3), (Fraction(5), Fraction(-1))), sc(Fraction(2), (Fraction(3), Fraction(-1))))))
out['bip_pi_coefficient_exact'] = [str(pi_coef[0]), str(pi_coef[1])]   # must be (0, 0)
out['tan_pi5_equals_sqrt(5-2sqrt5)'] = bool(((C.pi() / 5).tan() - (5 - 2 * arb(5).sqrt()).sqrt()).contains(0))
# bipyramid couplings: equatorial edges (i,i+1): both triangles use GE (side opposite the apex); apex edges (N,i): both use GP. Odd tables.
bipE = edges_of(bip)
okb = True
for e, ts in bipE.items():
    kinds = []
    for t in ts:
        apex = [v for v in t if v >= 5]
        assert len(apex) == 1
        kinds.append('GE' if apex[0] not in e else 'GP')
    okb = okb and kinds[0] == kinds[1]
out['bip_coupling_admissible'] = okb

# ---------------- (4) caps
Vstar = 10 * (C.pi() / 5).tan()
def b_n(n, R):
    cR = R.cos()
    return C.pi() / 3 * (R.sin() ** 2 / cR + n * ((n / (n - 1 - cR)) ** 2 - 1))
Rmax7 = arb(747) * C.pi() / 1800
out['b7_at_74.7deg'] = b_n(7, Rmax7).str(12)
out['b7_minus_Vstar'] = (b_n(7, Rmax7) - Vstar).str(8)
out['b7_gt_Vstar'] = bool(b_n(7, Rmax7) > Vstar)
cst = consts32.constants()
V32 = 60 * cst['mstar']
s341 = arb(341).sqrt()
small_cap = C.pi() / 3 * ((65 - 3 * s341) / 135 + 32 * ((3072 / (2901 - s341)) ** 2 - 1))
# same bound from its definition: inner cap pi cos R0 (tan R0 - tan w)^2, complement 32 M(2 pi (1 + cos z)/32), M(a) = pi((1 - a/2pi)^-2 - 1)
R0 = (arb(5) / 6).acos(); w = (arb(15) / 16).acos(); z = R0 - w
inner = C.pi() * R0.cos() * (R0.tan() - w.tan()) ** 2
a = 2 * C.pi() * (1 + z.cos()) / 32
Mz = C.pi() * ((1 - a / (2 * C.pi())) ** -2 - 1)
direct = (inner + 32 * Mz) / 3
out['f32_small_cap_bound'] = small_cap.str(15)
out['f32_small_cap_bound_from_definition'] = direct.str(15)
out['f32_small_cap_bound_minus_V32'] = (small_cap - V32).str(8)
out['f32_small_cap_gt_V32'] = bool(small_cap > V32) and bool(direct > V32)
out['f32_z_positive'] = bool(z > 0)
out['b32_at_45.1deg_minus_V32'] = (b_n(32, arb(451) * C.pi() / 1800) - V32).str(8)
out['b32_at_R0_minus_V32 (original lemma, for comparison)'] = (b_n(32, R0) - V32).str(8)
print(json.dumps(out, indent=1, default=str))
