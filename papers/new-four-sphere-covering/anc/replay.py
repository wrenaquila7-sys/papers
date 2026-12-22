"""Ball arithmetic for main.tex: the two finite checks and the values of Psi_*.

Run with  python3 -I -B anc/replay.py  (from any directory).
Requires python-flint, the Python interface to FLINT and Arb. Tested with
python-flint 0.9.0. The run takes a few seconds on one core.

Part 1  scalar functions of the exit cosine, their convexity, and the
        regular simplex
Part 2  the first finite check (concentration of the edges)
Part 3  the second finite check (Gaussian moments near the regular simplex)
Part 4  the values of Psi_* and the other constants printed in main.tex

All inequalities are assertions on Arb balls: a comparison of two balls is
true only if it holds for every pair of points in them. Floating point is
used to choose references and to print diagnostics. The script stops with an
AssertionError if any inequality cannot be verified.

Names in the code and in the paper:
  rr = psi, rh = d psi/dh, hh = h, l = ell, H = H, L = L, u = ell_2.
  In Part 2: U = kappa_1, D = kappa_2, q1 = M = largest nu = 5 s_+/4,
  T = T_nu and D - q1 U = D_nu at nu = q1, C = C, pen = P,
  gap = upper bound for Delta, u (in check_cut) = upper bound for eta,
  close = upper bound for Delta_eta.
  V = 3 V_*, E = E_*, A = A_*, de = dE_*/ds, N = Psi_*, m = mu_0 (in ea,
  integrand, values and local, elsewhere m is a midpoint),
  M (in local) = mu_0 - 4R/5 - sqrt(2) R.
"""

# ---- bookkeeping: begin
import builtins
import pathlib
import sys

if not __debug__:
    raise SystemExit("assertions are disabled: run without -O")

LINES = []


def print(*args, **kwargs):
    """print, and keep the line for the comparison with main.tex at the end"""
    LINES.append(" ".join(str(x) for x in args))
    builtins.print(*args, **kwargs)
    sys.stdout.flush()


print("PART 1")
# ---- bookkeeping: end

from flint import arb as R, ctx, acb

# ===== Part 1 =====
# working precision in bits
ctx.prec = 100
pi = R.pi()

# a fixed shift nu = 13/100. It enters only the last two entries of data, which are not used below
q = R(13) / 100

# psi as a function of the exit cosine c
def rr(c):
    return 4 / ((1 - c) ** 2 * (2 + c))

# derivative of psi with respect to h
def rh(c):
    return 16 / ((1 - c) ** 3 * (c + 3))

# h as a function of c
def hh(c):
    return 3 * (1 + c) ** 2 / (4 * (c + 2))

# (h, ell, H, L, ell_2, T_nu, D_nu) at the ball c, with nu = 13/100
def data(c):
    b = (1 - c * c).sqrt()
    H = 8 * b ** 5 / (5 * (3 * c.acos() - c * b * (5 - 2 * c * c)))
    L = H * (c + 3) / (3 * (1 + c) ** 3)
    h = hh(c)
    l = h * (1 - 4 * c / (5 * H))
    u = 2 / (5 * (c + 1) * (c + 2))
    T = H - q * L
    D = R(1) / 5 - q * u - T * l
    return (h, l, H, L, u, T, D)

# derivatives of ell, T_nu, D_nu with respect to h
def deriv(c, d):
    h, l, H, L, u, T, D = d
    hp = 3 * (c + 1) * (c + 3) / (4 * (c + 2) ** 2)
    Hp = 5 * H * (H - c) / (1 - c * c)
    Lp = L * (Hp / H + 1 / (c + 3) - 3 / (1 + c))
    lp = hp * (1 - 4 * c / (5 * H)) - 4 * h * (H - c * Hp) / (5 * H * H)
    Tp = Hp - q * Lp
    up = -u * (1 / (c + 1) + 1 / (c + 2))
    Dp = -q * up - Tp * l - T * lp
    return (lp / hp, Tp / hp, Dp / hp)

# second derivatives of psi and ell with respect to h
def second(c, d):
    H = d[2]
    r2 = 256 * (c + 2) ** 3 / (3 * (1 - c) ** 4 * (1 + c) * (c + 3) ** 3)
    l2 = (16 * (c + 2) ** 3
          * (H * (15 * c ** 3 + 45 * c ** 2 + 50 * c + 30) - (12 * c ** 4 + 36 * c ** 3 + 45 * c ** 2 + 39 * c + 8))
          / (15 * H * (c - 1) ** 2 * (c + 1) ** 2 * (c + 3) ** 3))
    return (r2, l2)

# psi'' > 6 and ell'' > 0 on [a, b] by bisection, returns the number of intervals used
def conv(a, b):
    x = a.union(b)
    r2, l2 = second(x, data(x))
    if r2 > 6 and l2 > 0:
        return 1
    assert b - a > R('1e-10')
    m = (a + b) / 2
    return conv(a, m) + conv(m, b)

# E_*, A_* and dE_*/ds for the regular simplex with sin^2 r = s
def ea(s):
    m = 5 * s / 4
    E = 10 * ((1 - m) / (4 - 3 * m)).acos() - 4 * pi
    A = 3 * ((1 - m) / (2 - m)).acos() - pi
    de = R(25) / 2 / ((4 - 3 * m) * ((3 - 2 * m) * (5 - 4 * m)).sqrt())
    return (E, A, de)

# A_* dE_*/ds on a complex ball, written with a logarithm so that the integrator
# can test whether the integrand is holomorphic there
def integrand(z, analytic):
    m = 5 * z / 4
    w = (1 - m) / (2 - m)
    ii = acb(0, 1)
    A = pi / 2 + 3 * ii * (ii * w + (1 - w * w).sqrt(analytic=analytic)).log(analytic=analytic)
    return R(25) / 2 * A / ((4 - 3 * m) * ((3 - 2 * m) * (5 - 4 * m)).sqrt(analytic=analytic))

# rigorous integral over [a, b], that is, 3 V_*(b) - 3 V_*(a)
def integ(a, b):
    return acb.integral(integrand, acb(a), acb(b)).real

# convexity on -0.92 <= c <= 0.9, on a mesh of width 1/1000 that is bisected where needed
n = 1000
print('convexity', sum((conv(R(i) / n, R(i + 1) / n) for i in range(-920, 900))))

# ---- bookkeeping: begin
print("PART 2")
# ---- bookkeeping: end

# ===== Part 2 =====
# (h, ell, L, kappa_1, H, kappa_2) at the ball c
def aug(c):
    h, l, H, L, u, T, D = data(c)
    U = u - L * l
    return (h, l, L, U, H, R(1) / 5 - H * l)

# mesh interval [i/1000, (i+1)/1000]: enclosures of ell, L, kappa_1, H, kappa_2,
# of their derivatives in h, and of psi'' and ell''
def augmented_box(i):
    a = R(i) / 1000
    b = R(i + 1) / 1000
    m = (a + b) / 2
    c = a.union(b)
    v = aug(m)
    d = data(c)
    h, l, H, L, u, T, D = d
    hp = 3 * (c + 1) * (c + 3) / (4 * (c + 2) ** 2)
    Hp = 5 * H * (H - c) / (1 - c * c) / hp
    Lp = L * (Hp / H + (1 / (c + 3) - 3 / (1 + c)) / hp)
    lp = deriv(c, d)[0]
    up = -u * (1 / (c + 1) + 1 / (c + 2)) / hp
    z = (lp, Lp, up - Lp * l - L * lp, Hp, -Hp * l - H * lp)
    w = tuple((s + t * (hh(c) - v[0]) for s, t in zip(v[1:], z)))
    return (w, z, *second(c, d))

# reference c_0 = j/1000 and the numbers (b_ell, b_L, b_kappa, b_T, b_D) on the exit cosines in boxes
# and on the tail. M = 5 s_+/4 is the largest value of nu. T_nu and D_nu are bounded at nu = 0 and nu = M.
def cut_bounds(j, boxes, ends, M):
    c = R(j) / 1000
    h, l, L, U, H, D = aug(c)
    q1 = M
    lh = deriv(c, data(c))[0]
    C = rh(c) / (l - h * lh)
    assert lh < 0 and 0 < C < 76 and (U > 0) and (q1 > 0)
    assert l + lh * (hh(R(9) / 10) - h) < R(1) / 5
    assert rh(c) + 6 * h > C * R(3) / (25 * h)

    def reduce(w):
        v, x, y, a, b = w
        return (v, x, y, a - q1 * x, b - q1 * y, a, b)

    def pen(i):
        ri, hi, li = ends[i]
        return ri - rr(c) + C * (h * (li - l) - l * (hi - h))
    T = H - q1 * L
    vec = (l, L, U, T, D - q1 * U, H, D)
    tc = R(9).union(10) / 10
    tl = R(20).union(28) / 100
    tH = tc
    tL = tH * (tc + 3) / (3 * (tc + 1) ** 3)
    tu = 2 / (5 * (tc + 1) * (tc + 2))
    assert tL > 0 and tu > 0
    tU = tu - tL * tl
    tail = reduce((tl, tL, tU, tH, R(1) / 5 - tH * tl))
    out = [((v - w).abs_upper() / pen(900).sqrt()).upper() for v, w in zip(tail, vec)]
    lo, hi = (j - 18, j + 18)
    rlow = llow = R(10 ** 10)
    for i in range(lo, hi):
        rlow = rlow.min(boxes[i][2].lower())
        llow = llow.min(boxes[i][3].lower())
    scale = ((rlow + C * h * llow.max(R(0))) / 2).sqrt()
    assert scale > 0 and lo in boxes and (hi - 1 in boxes)
    for i, (w, z, _, _) in boxes.items():
        if lo <= i < hi:
            t = reduce(z)
            sc = scale
        else:
            den = pen(i if i >= hi else i + 1)
            assert den > 0
            v = reduce(w)
            t = tuple((a - b for a, b in zip(v, vec)))
            sc = den.sqrt()
        for k in range(7):
            out[k] = out[k].max((t[k].abs_upper() / sc).upper())
    assert all((R(0) < x < 3 for x in out))
    return (c, h, l, L, U, lh, C, (*out[:3], out[3].max(out[5]), out[4].max(out[6])))

# one cell [a, b] in s: Delta, eta, Delta_eta = close, the errors e_f, and the left side of the
# inequality with right side 23/100, maximised over forty intervals of chi
def check_cut(a, b, V, j, data0, n):
    c, h, l, L, U, lh, C, B0 = data0
    s = a.union(b)
    mid = (a + b) / 2
    Vm = V + integ(a, mid)
    Vb = Vm + integ(mid, b)
    N = 2 + 2 * pi * ea(mid)[0] / Vm
    E, A, de = ea(s)
    NN = 2 + 2 * pi * E / V.union(Vb)
    grad = (NN - 2) * de / E * (1 - A * (NN - 2) / (2 * pi)) + C * h * h / (1 - s) ** 2
    gap = (N - 5 * rr(c) + C * (h * h / (1 - mid) - 5 * h * l) + grad.abs_upper() / (2 * n)).upper()
    assert gap > 0
    u = (gap / (3 - C * lh)).sqrt() / h
    assert u < 1
    close = gap / (1 - u)
    el, eL, eU, eT, eD = (x * close.sqrt() for x in B0)

    def rad(k):
        x = R(k).union(k + 1) / 40
        beta = (U - eU) * (2 - 3 * x * x / 5) + 3 * L * l * x * x - R(6).sqrt() * x * L * el
        assert beta > 0 and U > eU
        sigma = (beta + eL ** 2 / 2).sqrt() - eL / R(2).sqrt()
        assert sigma > 0
        return (eT / sigma + R(3).sqrt() * x * eD / (5 * sigma ** 2)).upper()
    val = R(0)
    for k in range(40):
        val = val.max(rad(k))
    return (Vb, val, gap)

# the 742 cells of width 1/2000 covering 1/2 <= s <= 871/1000, in eight bands
boxes = {i: augmented_box(i) for i in range(-750, 900)}
ends = {i: (rr(R(i) / 1000), hh(R(i) / 1000), data(R(i) / 1000)[1]) for i in range(-750, 901)}
n = 2000
ct = {j: float(1 - hh(R(j) / 1000) / (5 * data(R(j) / 1000)[1])) for j in range(-170, 481, 5)}
B = {}
V = pi ** 2 / 4 + integ(R(4) / 5, R(1) / 2)
for i in range(1000, 1742):
    a = R(i) / n
    b = R(i + 1) / n
    j = min(ct, key=lambda k: abs(ct[k] - (i + 0.5) / n))
    end = min((i // 100 + 1) * 100, 1742)
    key = (j, end)
    if key not in B:
        small = {k: w for k, w in boxes.items() if k >= 1000 - end}
        B[key] = cut_bounds(j, small, ends, R(5) * end / (4 * n))
    V, val, gap = check_cut(a, b, V, j, B[key], n)
    assert val < R(23) / 100
    if i % 100 == 0:
        worst = 0
    if float(val) > worst:
        worst = float(val)
        ind = (i, j, float(gap))
    if i == end - 1:
        print(end, round(worst, 6), ind)

# ---- bookkeeping: begin
print("PART 3")
# ---- bookkeeping: end

from itertools import combinations, product
from functools import lru_cache
from collections import Counter

# ===== Part 3 =====
# the ten pairs
ed = list(combinations(range(5), 2))
I = range(10)

# sorted exponents of xi_1, ..., xi_5 in a product of entries of B
def degrees(*ids):
    a = [0] * 5
    for k in ids:
        for j in ed[k]:
            a[j] += 1
    return tuple(sorted(a, reverse=True))

# the projections onto the two edge subspaces, multiplied by 30
PE = {(i, j): 15 if i == j else -5 if set(ed[i]) & set(ed[j]) else 5 for i, j in product(I, repeat=2)}
PL = {(i, j): 30 * (i == j) - 3 - PE[i, j] for i, j in product(I, repeat=2)}

# a k-fold product of entries of B contracted with the given matrices, as a combination of monomials
def form(k, *mats):
    out = Counter()
    for a in product(I, repeat=k):
        w = 1
        for n, M in enumerate(mats):
            w *= M[a[2 * n], a[2 * n + 1]]
        out[degrees(*a)] += w
    return tuple(out.items())

# powers of O, and the quadratic, mixed and quartic forms on the two subspaces
S = [form(k) for k in range(1, 5)]
sides = [(d, form(2, M), form(3, M), form(4, M, M)) for d, M in [(5, PE), (4, PL)]]

# the cubic tensor with a projection in each slot, entries as combinations of monomials
def triple(maps):
    ids = {a: degrees(*a) for a in product(I, repeat=3)}
    sets = sorted(set(ids.values()))
    a = {p: tuple((int(ids[p] == u) for u in sets)) for p in ids}
    for axis, M in enumerate(maps):

        def step(p):
            t = a.get
            line = [(M[p[axis], i], t(p[:axis] + (i,) + p[axis + 1:])) for i in I]
            return tuple((sum((v * row[k] for v, row in line)) for k in range(len(sets))))
        a = {p: step(p) for p in ids}
    return (sets, Counter(a.values()))
tt = [triple([PE] * (3 - k) + [PL] * k) for k in range(4)]

# moments of the regular Gaussian measure by integration by parts
from flint import arb_series
ctx.cap = 3

# s and V3 = 3 V_* may be balls or power series truncated at first order.
# raw(k) is the pair M_{n,0}(k), M_{n,1}(k). val(k) is the difference of the two
# normalised moments for degree below 8 and the moment on the positive orthant for degree 8.
def values(s, V3):
    m = 5 * s / 4
    r = m * (3 - 2 * m).sqrt()
    J = m * m * (5 - 4 * m).sqrt()
    E, A, _ = ea(s)
    base = {5: (V3 / J, (2 * pi * E - 3 * V3) / J), 3: (A / r, (2 * pi - A) / r), 1: (R(1), R(1))}

    @lru_cache(None)
    def raw(k):
        n = len(k)
        if k[0] == 0:
            return base[n]
        u = [k[0] - 1, *k[1:]]

        def rhs(i):
            if u[i] > 0:
                v = raw(tuple(sorted([p - (i == j) for j, p in enumerate(u)], reverse=True)))
                return (u[i] * v[0], u[i] * v[1])
            v, w = raw(tuple(sorted(u, reverse=True))[:-1])
            return (v, w - v)
        rows = [rhs(i) for i in range(n)]
        return tuple(((v[0] - (1 - m) / (m + n * (1 - m)) * sum(v)) / m for v in zip(*rows)))

    @lru_cache(None)
    def val(k):
        a, b = raw(k)
        p = a / base[5][0]
        return b / base[5][1] - p if sum(k) < 8 else p
    return val

# enclosures on the cell [a, b]: value at the midpoint plus derivative on the cell.
# Returns (w_1, ..., w_4), the triples (alpha, alpha', phi) for the two subspaces, and (vartheta_0, ..., vartheta_3).
def moments(a, b, V3a, V3b, V3m):
    cell = a.union(b)
    _, A, de = ea(cell)
    ctr = values((a + b) / 2, V3m)
    jet = values(arb_series([cell, 1]), arb_series([V3a.union(V3b), A * de]))

    @lru_cache(None)
    def val(k):
        z = jet(k)
        assert z.prec >= 2
        return ctr(k) + z[1] * R(-1).union(1) * (b - a) / 2

    def ev(weights):
        return sum((t * val(k) for k, t in weights))
    const = [ev(u) / d for u, d in zip(S, (1, 2, 6, 24))]
    lin = [(ev(v2) / (60 * d), ev(v3) / (60 * d), (ev(v4) / (24 * 900 * d)).upper()) for d, v2, v3, v4 in sides]
    cub = []
    for k, (ids, cnt) in enumerate(tt):
        d = 5 if k < 3 else 4
        z = [val(u) / (6 * 30 ** 3) for u in ids]
        norm2 = sum((n * sum((x * y for x, y in zip(z, row))).abs_upper() ** 2 for row, n in cnt.items()))
        cub.append((norm2 / d).sqrt().upper())
    ctr.cache_clear()
    jet.cache_clear()
    val.cache_clear()
    return (const, lin, cub)

# test of the recursion at s = 4/5, where the coordinates are independent half-normal variables
from math import prod
ortho = values(R(4) / 5, pi ** 2 / 4)
for D in range(1, 5):
    for k, _ in S[D - 1]:
        h = sum((x % 2 for x in k))
        v = (2 / pi) ** (h // 2) * prod((prod(range(x - 1, 0, -2)) for x in k))
        if D < 4:
            v *= R(-2 * h) / 5
        assert (ortho(k) - v).abs_upper() < R('1e-22')

# the signs and the final inequality on the cell [a, b], minimised over forty intervals of chi
def local(a, b, co, rad=R(6) / 25):
    (l, w2, w3, w4), ((ae, ce, phi_e), (af, cf, phi_l)), (u0, u1, u2, u3) = co
    assert l < 0 and w2 < 0 and (w3 < 0) and (w4 > 0) and (ce < 0) and (cf < 0)
    assert ae > 0 and af > 0 and (phi_e > 0) and (phi_l > 0)
    s = a.union(b)
    m = 5 * s / 4
    M = m - R(4) / 5 * rad - R(2).sqrt() * rad
    assert M > 0
    dmax = (R(15) / 100 * rad ** 2 / M).upper()
    k = (-l + w2 * dmax).lower()
    assert k > 0
    af = (af + k * R(15) / 100 / (m + R(2).sqrt() * rad)).lower()
    p = (R(3) / 2).sqrt() / (2 * m)
    z = (rad * (p + (p * p + R(12) / 100 / (m * (1 - s))).sqrt())).upper()
    assert z * 13 < 10
    val = R(2)
    for j in range(40):
        x = R(j).union(j + 1) / 40
        f = R(j + 1) / 40
        e = (R(1600 - j * j) / 1600).sqrt()
        q2 = (ae * (1 - x * x) + af * x * x).lower()
        q3 = u0 * e ** 3 + 3 * u1 * e ** 2 * f + 3 * u2 * e * f ** 2 + u3 * f ** 3
        w = phi_e.sqrt().sqrt() * e + phi_l.sqrt().sqrt() * f
        v = w4.upper().sqrt().sqrt() * R(15) / 100 * f * f * rad / M
        q4 = (w + v) ** 4 + w ** 4 * (13 * z / 10) / (1 - 13 * z / 10)
        val = val.min((q2 - rad * q3 - rad ** 2 * q4).lower())
    return val

# the same 742 cells as in Part 2
n = 2000
V = pi ** 2 / 4 + integ(R(4) / 5, R(1) / 2)
for i in range(1000, 1742):
    a = R(i) / n
    b = R(i + 1) / n
    Vm = V + integ(a, (a + b) / 2)
    Vb = Vm + integ((a + b) / 2, b)
    co = moments(a, b, V, Vb, Vm)
    val = local(a, b, co)
    assert val > R(1) / 20
    if i % 100 == 0:
        low = 3
    if float(val) < low:
        low = float(val)
        ind = i
    if i % 100 == 99 or i == 1741:
        print(i, low, ind)
    V = Vb

# ---- bookkeeping: begin
print("PART 4")


def psi_star(num, den):
    """Psi_*(num/den) from Schlaefli's formula, integrated from s = 4/5"""
    s = R(num) / den
    return 2 + 2 * pi * ea(s)[0] / (pi ** 2 / 4 + integ(R(4) / 5, s))


# values and inequalities for Psi_* stated in main.tex
assert psi_star(871, 1000) < 8 and psi_star(23, 25) < 7
assert psi_star(870859, 1000000) > 8 and psi_star(870860, 1000000) < 8
assert psi_star(87, 100) > 8 and psi_star(8334, 10000) < 9

# The map of Section 1.2. With x = 1 - s = cos^2 r the two count bounds read
#   m' >= 5 + 25 x (equality only for m' = 6, 10)  and  m' >= 10 + (4/pi)(5 - 1/x) (equality only for m' = 10).
# s_13 = 0.7195..., s_12 = 0.7436..., s_11 = 0.7702..., and the end point 1 - 4/(20 - pi) = 0.7627...
assert psi_star(7195, 10000) > 13 and psi_star(7196, 10000) < 13
assert psi_star(7436, 10000) > 12 and psi_star(7437, 10000) < 12
assert psi_star(7702, 10000) > 11 and psi_star(7703, 10000) < 11
assert R("0.7627") < 1 - 4 / (20 - pi) < R("0.7628")
# at the right ends 0.72 and 0.76 the first bound with its equality case forces 13 and 12 caps
assert psi_star(72, 100) < 13 and psi_star(76, 100) < 12
# for s >= s_11 the first bound suffices: Psi_* is at most 11, 10, 9, 8, 7, 6 from s_11, 0.80, 0.84, 0.88, 0.92, 0.96 on
assert psi_star(84, 100) < 9 and psi_star(88, 100) < 8
# on (1/2, s_13) the first bound with its equality case allows fewer than Psi_* caps:
# it allows 14, 15, 16, 17, 18 caps at s = 0.68, 0.64, 0.60, 0.56, 0.52 and Psi_* is larger there
for count, num in ((14, 68), (15, 64), (16, 60), (17, 56), (18, 52)):
    assert psi_star(num, 100) > count
# and the second bound is weaker than the first for 0.28 <= x <= 1/2: the difference of the right sides
# 25 x - 5 - 20/pi + 4/(pi x) is positive at x = 0.28 and increasing for x >= 0.28
xc = R(28) / 100
assert 25 * xc - 5 - 20 / pi + 4 / (pi * xc) > 0 and 25 - 4 / (pi * xc * xc) > 0
# on (0.72, s_12) both bounds allow 12 caps, and on (0.7627..., s_11) both allow 11 caps
assert 10 + 4 / pi * (5 - 1 / xc) < 12

# Theorem 1 against the two count bounds for m >= 11 caps: s_m is larger than 1 - (m - 5)/25 and than
# 1 - 1/(5 + (pi/4)(10 - m)). For 18 <= m <= 29 the first number is at most 12/25 and Psi_*(1/2) > 29.
# For m >= 30 the first bound is empty, and the second is empty for m >= 16.
for count in range(11, 18):
    assert psi_star(30 - count, 25) > count
for count, num in ((11, 7628), (12, 7084), (13, 6219)):
    assert 1 - 1 / (5 + pi / 4 * (10 - count)) < R(num) / 10000 and psi_star(num, 10000) > count
for count in (14, 15):
    assert 1 - 1 / (5 + pi / 4 * (10 - count)) < R(1) / 2
assert 5 + pi / 4 * (10 - 16) < 1 and psi_star(1, 2) > 29
assert R("29.9595") < psi_star(1, 2) < R("29.9596")
assert R("7.99647") < psi_star(871, 1000) < R("7.99648")
assert R("6.84907") < psi_star(23, 25) < R("6.84908")
assert psi_star(4, 5).contains(10) and psi_star(24, 25).contains(6)
assert (psi_star(4, 5) - 10).abs_upper() < R("1e-20")
assert (psi_star(24, 25) - 6).abs_upper() < R("1e-20")
print("Psi_*: 1/2 ->", psi_star(1, 2), " 0.871 ->", psi_star(871, 1000), " 0.92 ->", psi_star(23, 25))

# the table of main.tex: upper bounds for the first finite check, lower bounds for the second
TABLE_UPPER = ("0.211", "0.204", "0.189", "0.165", "0.132", "0.083", "0.129", "0.226")
TABLE_LOWER = ("0.314", "0.271", "0.236", "0.208", "0.184", "0.162", "0.132", "0.061")
part = {name: LINES.index(name) for name in ("PART 1", "PART 2", "PART 3", "PART 4")}
upper = [float(x.split()[1]) for x in LINES[part["PART 2"] + 1:part["PART 3"]]]
lower = [float(x.split()[1]) for x in LINES[part["PART 3"] + 1:part["PART 4"]]]
assert len(upper) == 8 and len(lower) == 8
for printed, value in zip(TABLE_UPPER, upper):
    assert value + 1e-6 < float(printed) < value + 2e-3, (printed, value)
for printed, value in zip(TABLE_LOWER, lower):
    assert value - 2e-3 < float(printed) < value - 1e-6, (printed, value)
assert 0.2256 < max(upper) < 0.2257 and 0.0618 < min(lower) < 0.0619

# the remark of main.tex on the width of the cells: the second finite check on a cell of width 1e-5 ending at 0.871
b = R(871) / 1000
a = b - R("1e-5")
V = pi ** 2 / 4 + integ(R(4) / 5, a)
Vm = V + integ(a, (a + b) / 2)
Vb = Vm + integ((a + b) / 2, b)
narrow = local(a, b, moments(a, b, V, Vb, Vm))
assert narrow > R(14) / 100
print("second finite check on [0.87099, 0.871]: lower bound", float(narrow))

# diagnostics quoted in main.tex (not needed for the proofs)
first = LINES[part["PART 1"] + 1:part["PART 2"]]
quoted = {
    "bisection intervals 67815": first == ["convexity 67815"],
}
for name, ok in quoted.items():
    if not ok:
        print("NOTE: diagnostic differs from the number quoted in main.tex:", name)

# when main.tex is next to this directory, check that it prints the same table
source = pathlib.Path(__file__).resolve().parents[1] / "main.tex"
if source.is_file():
    text = "".join(source.read_text(encoding="ascii").split())
    for k in range(8):
        row = "&" + TABLE_UPPER[k] + "&" + TABLE_LOWER[k]
        assert text.count(row) == 1, ("table row not found in main.tex", row)
    for needle in ("871/1000", "23/100", "6/25", "0.2257", "0.0618", "67{,}815", "29.9595", "0.870859", "0.870860",
                   "0.7195", "0.7196", "0.7436", "0.7437", "0.7702", "0.7703", "0.7627", "7.99647", "6.84907", "0.14"):
        assert needle in text, ("constant not found in main.tex", needle)
    print("main.tex: table and constants agree")
else:
    print("main.tex not found next to anc: table not compared with the text")

print("PASS - all inequalities verified")
# ---- bookkeeping: end
