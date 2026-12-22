"""Replay of the calculations for the exponent 0.908 (Section 8 and Appendix B of main.tex).

Run in the directory that contains main.tex:

    nice -n 10 python3 -I -B anc/cert908.py

The program uses the Python 3 standard library only. Exponents are integers in millionths.
Part 1 checks the three data files with exact integers and gives the directed bounds of the evaluation.
Part 2 repeats the exponent tests of Section 6 with exact fractions, written separately from part 1.
Part 3 computes the same coefficients in floating point with Gauss-Legendre quadrature.
Part 4 compares the output and the printed constants with main.tex, whose SHA-256 digest is fixed below.
The exit status is 0 only if every check passes.
"""
import hashlib
import math
import re
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

ANC = Path(__file__).resolve().parent
MAIN = ANC.parent / 'main.tex'
MAIN_SHA256 = 'd410de0369334d14cbf4aa8dc759d250de72f47356b12df0db8327f0de04276f'
DATA = ('prime908.txt', 'triple908.txt', 'gain908.txt')

M = 10**6          # one in millionths
S = 10**20         # scale of the directed bounds
U = 908000         # u = 0.908
HP = 999999        # length exponent h on primes
HS = 907999        # length exponent h on the reflected products
A0 = 93000         # a = 0.093
B0 = 292000        # b = 0.292
OUT = []


def say(*items):
    line = ' '.join(str(x) for x in items)
    OUT.append(line)
    print(line, flush=True)


def up(x, y):
    return -((-x) // y)


# ---------------------------------------------------------------- part 1: exact integers

def logsmall(p, q):
    """Lower bound for S*log(p/q), q <= p <= 2q, from 2*atanh((p-q)/(p+q)) through the power 45."""
    assert q <= p <= 2 * q
    x = p - q
    y = p + q
    z = x * S // y
    x *= x
    y *= y
    tot = 0
    for j in range(1, 46, 2):
        tot += z // j
        if not z:
            break
        z = z * x // y
    return 2 * tot


LN2 = logsmall(2, 1)


def logbound(p, q, upper):
    """Directed bound for S*log(p/q), p >= q > 0. The upper bound adds 120 units per logarithm."""
    assert p >= q > 0
    k = p.bit_length() - q.bit_length()
    if q << k > p:
        k -= 1
    return k * LN2 + logsmall(p, q << k) + (120 * (k + 1) if upper else 0)


def logq(x, upper):
    return logbound(x.numerator, x.denominator, upper)


def first_marks(end, lev, n=60000):
    """Lower bound for S*f_1(D/a)/E and upper bound for S times the mark integral on [a, end) over E."""
    D = Q(lev * U, M)
    s = D / A0
    assert 5 < s < 6 and 1 < (D - end) / A0 < 3
    width = (s - 4) / n

    def logm(t):
        return logq(t * (D - A0) / (A0 * (D - t)), True)
    lo = logq(s - 1, False)
    hi = logm(end)
    for j in range(n):
        l = 3 + j * width
        r = l + width
        m = width / (r - 1)
        lo += logq(l - 2, False) * logq((s - 1) / r, False) * m.numerator // (m.denominator * S)
        m = width / (l - 1)
        hi += up(logq(r - 2, True) * logm(min(Q(end), D - l * A0)) * m.numerator, m.denominator * S)
    return lo * s.denominator // s.numerator, up(hi * A0 * D.denominator, 2 * D.numerator)


def triple(tab, flag, mesh=3, step=100):
    """Upper bound for S*C_{3,i}/E, i = flag, by outward rectangles of width 1/(3*10^6) in w."""
    Q0 = mesh * M
    A = mesh * (A0 if flag else B0)
    B = mesh * B0
    total = 0
    for l in range(Q0 // 3, Q0 - A - B):
        r = l + 1
        i = (min(l, Q0 - r) - 333000 * mesh) // (step * mesh)
        assert 0 <= i < len(tab)
        t0 = max(A, Q0 - 2 * r)
        t1 = min((Q0 - l + 1) // 2, Q0 - l - B, B if flag else Q0)
        if t1 <= t0:
            continue
        V = Q0 - r
        assert t1 < V
        L = logbound(t1 * (V - t0), t0 * (V - t1), True)
        total += up(L * A0 * Q0, l * V * tab[i] * (flag + 1))
    return total


def quartet(n=6000):
    """Upper bound for S*C_{4,1}/E with d_4 = h_S - 0.500130 and the majorant z^2/4 - z^3/6 + 5z^4/48."""
    length = Q(M - 3 * B0 - A0, n)
    d = HS - 500130
    total = 0
    for j in range(n):
        left = A0 + length * j
        z = (M - left) / B0 - 3
        assert 0 <= z < Q(21, 100)
        major = z * z * (Q(1, 4) - z / 6 + 5 * z * z / 48)
        v = length * major * A0 * M / (2 * d * left * (M - left - length))
        total += up(S * v.numerator, v.denominator)
    return total


def test(H, l, r, d, ctx, sig, beta, t, mark=0):
    """The tests of Section 6 at stride exponent 0 on the 8 corners of one cell. Thresholds: 2 millionths."""
    assert ctx in ('moving', 'outer', 'direct1', 'direct2')
    rho = d - sig
    assert rho >= mark and 0 < H - 500130 - rho <= sig < d and beta >= 0 and t >= 0 and d < H
    m = 1 + (ctx == 'direct2')
    for v, R, s in product([l, r], [0, rho], [H - 500130 - rho, sig]):
        j = v - 1
        z = R + 2 * s + v - H
        assert min(H + v - M - 1 - R, s, j - s, H - R - 2 * s - 1) >= 2
        assert m * s - z - beta >= 4
        if ctx.startswith('direct'):
            q = R + (2 + m) * s
            assert min(q - 4 * z, 2 * j - q - 4 * z - max(M - H - beta, 0)) >= 8
        else:
            if ctx == 'outer':
                p, q = R, 3 * s
            else:
                p, q = 2 * s, R + s
            assert j - p - t >= 2 and t - 4 * z >= 8 and q - 8 * z >= 16
            assert 2 * j - q - 8 * z - max(0, M - H + p + t - j - beta) >= 16


def smooth(l, r, d):
    """Test 2 of Section 8 on the band [l, r] at level d: smooth translate, cap depending on v."""
    assert 0 < l < r < 450000 and HS - 500130 < d < HS
    for v in [l, r]:
        rho = v - (M - HS) - 6
        sig = d - rho
        assert 0 < rho and 0 < HS - 500130 - rho <= sig < d
        t = 2 * max(0, d + sig + v - HS) + 9
        for R, s in product([0, rho], [HS - 500130 - rho, sig]):
            j = v - 1
            z = R + 2 * s + v - HS
            assert min(HS + v - M - 1 - R, s, j - s, HS - R - 2 * s - 1) >= 2
            assert j - s - t >= 2 and t - 2 * z >= 4 and R + s - 4 * z >= 8
            assert 2 * j - R - s - 4 * z - max(0, M - HS + s + t - j) >= 8


def primes(lines):
    """The 26 ranges of marks: Type III intervals and the cells of the balanced split."""
    H = HP
    cut = H - 500130
    assert 60 * (M - HS + 1100) < 22 * 280000 and B0 > 280000 and 4 * B0 > M and 3 * B0 + A0 < M
    data = iter(lines)
    rows = []
    heads = []
    n = 0
    pm = 0
    pmin = M
    for mu in range(297000, 322001, 1000):
        m, d, sig, number = map(int, next(data).split())
        assert m == mu and 2 * m > d and 2 * A0 * M < d * U and 500000 < d < 550000
        assert 100000 < sig - 2 < sig < 120000
        r = d
        step = 5
        while r > cut:
            l = max(cut, r - step)
            delta = 2 * m - l
            assert 500000 < r < 650000 and 0 < delta < 250000
            surplus = 18 * (sig - 2) - M - 28 * (r - 500000) - 4 * delta
            assert surplus > 0
            pmin = min(pmin, surplus)
            pm += 1
            r = l
            step *= 2
        left = 500000 - sig - 4
        for _ in range(number):
            l, r, ctx, c, be, t = next(data).split()
            l, r, c, be, t = map(int, [l, r, c, be, t])
            assert left == l < r <= 500000
            test(H, l, r, d, ctx, c, be, t, m)
            left = r
            n += 1
        assert left == 500000
        rows.append((min(B0, (m * U - 1) // M), d))
        heads.append((m, d, sig, number))
    assert next(data, None) is None and rows[-1][0] == B0
    return rows, heads, n, pm, pmin


def switches(lines):
    tab = []
    for line in lines:
        l, d, ctx, c, be, t = line.split()
        l, d, c, be, t = map(int, [l, d, c, be, t])
        assert l == 333000 + 100 * len(tab)
        test(HS, l, l + 100, d, ctx, c, be, t)
        tab.append(d)
    assert len(tab) == 1670 and A0 + B0 > 333334 and B0 < 333333 and 2 * B0 < 666666
    return tab


def gain(lines, tab):
    """Tests 1 and 2 for each line, and lower bounds for S times the savings over E, by sector."""
    out = [0, 0]
    cnt = 0
    last = 0
    rects = []
    for row in lines:
        l, v, d = map(int, row.split())
        r = l + 250
        assert A0 <= l and r * 3 < M and l >= last and (l >= B0 or r <= B0)
        last = r
        j = int(l < B0)
        assert 370000 <= v <= 440000 and 3 * v <= M + l
        assert d <= min(tab[(v - 10 - 333000) // 100:])
        smooth(M - v - r - 10, v + 10, d)
        cnt += 1
        for w in range(((M - l + 199) // 200) * 100, min(500000, M - r - max(B0, r)) - 99, 100):
            assert M - l <= 2 * w and M - r - w - 100 >= max(B0, r)
            D = tab[(w - 333000) // 100]
            if D >= d:
                continue
            rects.append((l, w, d, D, j))
            out[j] += (S * 4 * M * A0 * 250 * 100 * (d - D)) // ((1 + j) * r * (M - l) ** 2 * D * d)
    return out, cnt, rects


def primeprice(rows):
    x, lev = rows[0]
    lo, hi = first_marks(x, lev)
    for y, d in rows[1:]:
        D = Q(d * U, M)
        assert x < y and 1 < (D - y) / A0 < (D - x) / A0 < 3
        hi += up(A0 * D.denominator * logq(y * (D - x) / (x * (D - y)), True), 2 * D.numerator)
        x = y
    return lo, hi


# ---------------------------------------------------------------- part 2: exact fractions

def margins(method, v, rp, sp, h, beta, t, delta=0):
    """Domain margins and squared-error margins of Section 6, in millionths, as exact fractions."""
    j = v - delta - 1
    z = delta + rp + 2 * sp + v - h
    tau = M - h
    out = [h + v - M - delta - rp - 1, sp, j - sp, h - delta - rp - 2 * sp - 1]
    if method in ('direct1', 'direct2'):
        m = 1 if method == 'direct1' else 2
        c0 = rp + (2 + m) * sp
        out += [Q(m * sp - z - beta, 2), Q(c0, 4) - z, Q(j, 2) - Q(c0, 4) - z - Q(max(tau - beta, 0), 4)]
    elif method in ('outer', 'moving'):
        p0, c0 = (rp, 3 * sp) if method == 'outer' else (2 * sp, rp + sp)
        out += [Q(sp - z - beta, 2), j - p0 - t, Q(t, 4) - z, Q(c0, 8) - z,
                Q(2 * j - c0 - 8 * z - max(tau + p0 + t - j - beta, 0), 8)]
    elif method == 'smooth':
        p0, c0 = sp, rp + sp
        out += [j - p0 - t, Q(t, 2) - z, Q(c0, 4) - z, Q(2 * j - c0 - 4 * z - max(tau + p0 + t - j, 0), 4)]
    else:
        raise ValueError(method)
    return min(out)


def cell_min(method, v0, v1, d, cap, h, beta, t):
    rho = d - cap
    th = h - 500130
    assert 0 <= rho and 0 < th - rho <= cap < d
    return min(margins(method, v, rp, sp, h, beta, t)
               for v, rp, sp in product((v0, v1), (0, rho), (th - rho, cap)))


def band_min(vlo, vhi, d, h=HS):
    th = h - 500130
    best = None
    for v in (vlo, vhi):
        rho = v - (M - h) - 6
        cap = d - rho
        assert 0 < rho and 0 < th - rho <= cap < d
        t = 2 * max(0, d + cap + v - h) + 9
        for rp, sp in product((0, rho), (th - rho, cap)):
            val = margins('smooth', v, rp, sp, h, 0, t)
            best = val if best is None or val < best else best
    return best


def second(prime_lines, triple_lines, gain_lines):
    rows = []
    i = 0
    while i < len(prime_lines):
        m, d, sig, n = map(int, prime_lines[i].split())
        cells = [prime_lines[i + 1 + k].split() for k in range(n)]
        rows.append((m, d, sig, cells))
        i += n + 1
    worst_p = None
    for m, d, sig, cells in rows:
        left = 500000 - sig - 4
        for l, r, ctx, c, be, t in cells:
            l, r, c, be, t = int(l), int(r), int(c), int(be), int(t)
            assert l == left and d - c >= m
            left = r
            val = cell_min(ctx, l, r, d, c, HP, be, t)
            worst_p = val if worst_p is None or val < worst_p else worst_p
        assert left == 500000
    tab = []
    worst_t = None
    for k, line in enumerate(triple_lines):
        l, d, ctx, c, be, t = line.split()
        l, d, c, be, t = int(l), int(d), int(c), int(be), int(t)
        assert l == 333000 + 100 * k
        val = cell_min(ctx, l, l + 100, d, c, HS, be, t)
        worst_t = val if worst_t is None or val < worst_t else worst_t
        tab.append(d)
    worst_b = None
    for line in gain_lines:
        l, V, d = map(int, line.split())
        r = l + 250
        assert min(tab[(V - 10 - 333000) // 100:]) >= d and 3 * V <= M + l and 370000 <= V <= 440000
        val = band_min(M - V - r - 10, V + 10, d)
        worst_b = val if worst_b is None or val < worst_b else worst_b
    # Type III conditions of Theorem 2.8(v): 18 sigma' - 1 - 56 varpi - 4 delta > 0, varpi < 1/12, delta < 1/4.
    cut = HP - 500130
    least = None
    longest = 0
    prev = A0
    for m, d, sig, cells in rows:
        end = min(B0, (U * m - 1) // M)
        assert Q(end * M, U) < m and prev < end
        prev = end
        sp = sig - 2
        r = d
        step = 5
        while r > cut:
            l = max(cut, r - step)
            w2 = r - 500000
            delta = 2 * m - l
            assert max(d - l, Q(2 * end * M, U) - l) <= delta
            assert 0 < Q(w2, 2) < Q(M, 12) and 0 < delta < Q(M, 4)
            val = 18 * sp - M - 28 * w2 - 4 * delta
            assert val > 0
            least = val if least is None or val < least else least
            r = l
            step *= 2
        assert 2 * sig > 110000
        longest = max(longest, 500000 - sig + d)
    return worst_p, worst_t, worst_b, least, longest


# ---------------------------------------------------------------- part 3: floating point

def legendre_rule(n):
    nodes = []
    weights = []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0 = 1.0
            p1 = x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        p0 = 1.0
        p1 = x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dp = n * (x * p1 - p0) / (x * x - 1)
        nodes.append(x)
        weights.append(2 / ((1 - x * x) * dp * dp))
    return nodes, weights


GX, GW = legendre_rule(12)


def quad(f, lo, hi, parts=1):
    total = 0.0
    width = (hi - lo) / parts
    for k in range(parts):
        a = lo + k * width
        b = a + width
        half = (b - a) / 2
        mid = (a + b) / 2
        total += half * sum(w * f(mid + half * x) for x, w in zip(GX, GW))
    return total


def f1(s):
    """f_1(s)/E for 5 < s < 6, by (15)."""
    return (math.log(s - 1) + quad(lambda v: math.log(v - 2) * math.log((s - 1) / v) / (v - 1), 3, s - 1, 8)) / s


def big_f1(x):
    """F_1(x)/E for 1 <= x <= 5."""
    if x <= 3:
        return 1 / x
    return (1 + quad(lambda v: math.log(v - 2) / (v - 1), 3, x, 4)) / x


def prime_side(heads, loss=0.0):
    a = A0 / M
    ends = [min(B0, (U * m - 1) // M) / M for m, d, sig, n in heads]
    D1 = U / M * (heads[0][1] / M - loss)
    lower = f1(D1 / a)
    mark = 0.0
    lo = a
    for k, (m, d, sig, n) in enumerate(heads):
        D = U / M * (d / M - loss)
        hi = ends[k]
        if k == 0:
            tb = D - 3 * a
            mark += 0.5 * quad(lambda t: big_f1((D - t) / a) / t, lo, tb, 16)
            mark += a / (2 * D) * math.log(hi * (D - tb) / (tb * (D - hi)))
        else:
            mark += a / (2 * D) * math.log(hi * (D - lo) / (lo * (D - hi)))
        lo = hi
    return lower, mark


def switched_side(tab):
    a = A0 / M
    b = B0 / M
    out = []
    for i in (0, 1):
        bi = b if i == 0 else a
        wmax = 1 - b - bi
        cuts = {1 / 3, wmax, (1 - bi) / 2, (1 - b) / 2, 1 - 2 * b, 0.5}
        for k in range(len(tab) + 1):
            c = (333000 + 100 * k) / M
            for x in (c, 1 - c):
                if 1 / 3 < x < wmax:
                    cuts.add(x)
        cuts = sorted(x for x in cuts if 1 / 3 <= x <= wmax)
        total = 0.0
        for L, R in zip(cuts[:-1], cuts[1:]):
            mid = (L + R) / 2
            v = min(mid, 1 - mid)
            lev = tab[min(int((v * M - 333000) // 100), len(tab) - 1)] / M

            def g(w):
                R0 = 1 - w
                t0 = max(bi, 1 - 2 * w)
                t1 = min(R0 / 2, R0 - b) if i == 0 else min(R0 / 2, R0 - b, b)
                if t1 <= t0:
                    return 0.0
                return math.log(t1 * (R0 - t0) / (t0 * (R0 - t1))) / (w * R0)
            total += quad(g, L, R) / lev
        out.append(a / (1 + i) * total)
    theta = (HS - 500130) / M

    def g3(z):
        return quad(lambda y: math.log(1 + y) / (2 + y), 0, z)
    out.append(a / (2 * theta) * quad(lambda t: g3((1 - t) / b - 3) / (t * (1 - t)), a, 1 - 3 * b, 8))
    return out


def savings(rects):
    a = A0 / M
    out = [0.0, 0.0]
    for l, w, d, D, j in rects:
        L = l / M
        R = (l + 250) / M

        def g(x):
            return (math.log(R / (1 - x - R)) - math.log(L / (1 - x - L))) / ((1 - x) * x)
        out[j] += a / (1 + j) * quad(g, w / M, (w + 100) / M) * (M / D - M / d)
    return out


# ---------------------------------------------------------------- part 4: main.tex

def table_cells(tex, label):
    """The cells of the data rows of the tabular after the given label, as stripped strings."""
    i = tex.index('\\label{' + label + '}')
    body = tex[i:tex.index('\\end{tabular}', i)]
    body = body[body.index('\\midrule'):]
    cells = []
    for line in body.splitlines():
        line = line.strip()
        if not line or line.startswith('\\midrule') or line.startswith('\\bottomrule') or line.startswith('\\addlinespace'):
            continue
        line = line[:-2] if line.endswith('\\\\') else line
        cells.append([c.strip() for c in line.split('&')])
    return cells


def compare(tex, out, expected_rows, expected_price, phrases):
    bad = []
    marker = 'Its output is the following.'
    i = tex.index(marker)
    j = tex.index('\\begin{Verbatim}', i)
    j = tex.index('\n', j) + 1
    k = tex.index('\\end{Verbatim}', j)
    printed = tex[j:k].splitlines()
    if printed[:-3] != out:
        bad.append('output block')
    if printed[-3:] != ['main.tex: digest OK', 'main.tex: printed constants OK', 'all checks passed']:
        bad.append('status lines of the output block')
    if table_cells(tex, 'tab:rows') != expected_rows:
        bad.append('Table of ranges')
    got = [row[-2:] for row in table_cells(tex, 'tab:price908')]
    if got != expected_price:
        bad.append('Table of the evaluation')
    flat = ' '.join(tex.split())
    for p in phrases:
        if flat.count(' '.join(p.split())) != 1:
            bad.append('phrase: ' + p)
    return bad


def fixed(x, places):
    return f'{x:.{places}f}'


def main():
    if not __debug__:
        sys.exit('run without -O: the checks use assert')
    assert 18 * S < 8 * 47 * 3**47 and 46 * 17 < 8 * 119
    data_only = sys.argv[1:] == ['--data-only']
    if sys.argv[1:] and not data_only:
        sys.exit('usage: python3 -I -B anc/cert908.py [--data-only]')
    text = {}
    digest = {}
    for name in DATA:
        raw = (ANC / name).read_bytes()
        digest[name] = hashlib.sha256(raw).hexdigest()
        text[name] = raw.decode('ascii').splitlines()
    say('part 1, exact integers')
    rows, heads, ncell, npm, pmin = primes(text['prime908.txt'])
    say('prime side:', len(rows), 'ranges,', ncell, 'cells,', npm, 'Type III intervals, least excess', pmin)
    tab = switches(text['triple908.txt'])
    say('switched triples:', len(tab), 'cells, levels', min(tab), 'to', max(tab))
    g, nb, rects = gain(text['gain908.txt'], tab)
    say('split lines:', nb, 'bands,', len(rects), 'rectangles')
    lo, hi = primeprice(rows)
    costs = [triple(tab, 0), triple(tab, 1), quartet()]
    val = lo - hi
    first = val - up(U * sum(costs), M)
    net = val - up(U * (sum(costs) - sum(g)), M)
    assert net > 0
    say('directed bounds over E in units of 1e-20:')
    say('  lower prime term', lo)
    say('  upper mark terms', hi)
    say('  upper switched terms', *costs)
    say('  lower savings', *g)
    say('  net without savings', first)
    say('  net, lower bound', net)
    say('part 2, exact fractions')
    wp, wt, wb, least, longest = second(text['prime908.txt'], text['triple908.txt'], text['gain908.txt'])
    say('least margins in millionths: prime cells', wp, 'triple cells', wt, 'smooth bands', wb)
    say('least 18 sigma_PM - 1 - 56 varpi - 4 delta in millionths', least, 'longest free slot', fixed(longest / M, 6))
    say('part 3, floating point, values over E')
    lower, mark = prime_side(heads)
    c30, c31, c41 = switched_side(tab)
    s0, s1 = savings(rects)
    base = lower - mark - U / M * (c30 + c31 + c41)
    acc = base + U / M * (s0 + s1)
    assert lo < lower * S and hi > mark * S and costs[0] > c30 * S and costs[1] > c31 * S and costs[2] > c41 * S
    assert g[0] < s0 * S and g[1] < s1 * S and net < acc * S and first < base * S
    left = 0.0
    right = 1e-4
    assert acc > 0 and prime_side(heads, right)[0] - prime_side(heads, right)[1] - (lower - mark) + acc < 0
    for _ in range(40):
        mid = (left + right) / 2
        lw, mk = prime_side(heads, mid)
        if lw - mk - (lower - mark) + acc > 0:
            left = mid
        else:
            right = mid
    acc_list = [lower, mark, c30, c31, c41, s0, s1, acc]
    say('  prime term', fixed(lower, 10))
    say('  mark terms', fixed(mark, 10))
    say('  switched terms', fixed(c30, 10), fixed(c31, 10), fixed(c41, 10))
    say('  savings', fixed(s0, 10), fixed(s1, 10))
    say('  net without savings', fixed(base, 10))
    say('  net', fixed(acc, 10))
    say('  uniform loss in the prime levels at which the net vanishes', f'{left:.1e}')
    if data_only:
        print('main.tex not compared')
        sys.exit(2)
    tex_raw = MAIN.read_bytes()
    tex = tex_raw.decode('ascii')
    ok = True
    if hashlib.sha256(tex_raw).hexdigest() != MAIN_SHA256:
        print('main.tex: DIGEST DIFFERS')
        ok = False
    expected_rows = []
    half = 13
    for k in range(half):
        line = []
        for kk in (k, k + half):
            m, d, sig, n = heads[kk]
            line += [str(kk + 1), fixed(rows[kk][0] / M, 6), fixed(d / M, 6), fixed(sig / M, 6), f'{n:,}']
        expected_rows.append(line)
    directed = [lo, hi] + costs + g + [net]
    expected_price = [['0.' + str(x).rjust(20, '0'), fixed(y, 10)] for x, y in zip(directed, acc_list)]
    phrases = [
        'checks %s prime cells' % f'{ncell:,}',
        'There are %s such rectangles.' % f'{len(rects):,}',
        'The %d intervals of all ranges' % npm,
        'is \\(%d\\cdot10^{-6}\\)' % least,
        'at most \\(%s\\)' % fixed(longest / M, 6),
        'The levels range from \\(%s\\) to \\(%s\\).' % (fixed(min(tab) / M, 6), fixed(max(tab) / M, 6)),
        'has %d lines' % nb,
        '%s triple cells' % f'{len(tab):,}',
        'The net lower bound is \\(0.%s\\).' % str(net).rjust(20, '0'),
        'about \\(%s\\cdot10^{-5}\\)' % f'{acc * 1e5:.4f}',
        'about \\(%s\\cdot10^{-4}\\)' % f'{base * 1e4:.4f}',
        'about \\(%s\\cdot10^{-5}\\) in all prime levels' % f'{left * 1e5:.1f}',
    ]
    assert 356 * net > 9 * 10**17
    bad = compare(tex, OUT, expected_rows, expected_price, phrases)
    for item in bad:
        print('main.tex: DIFFERS in', item)
    if bad:
        ok = False
    for name in DATA:
        if tex.count(digest[name]) != 1:
            print('main.tex: digest of', name, 'not printed once')
            ok = False
    if not ok:
        print('CHECKS FAILED')
        sys.exit(1)
    print('main.tex: digest OK')
    print('main.tex: printed constants OK')
    print('all checks passed')


if __name__ == '__main__':
    main()
