#!/usr/bin/env python3
"""Exact arithmetic for
The simplicial density of hyperbolic ball packings increases with the radius.

Run  python3 anc/replay.py  in the extracted source directory.
Only the Python standard library is used. Every comparison is between exact
rational numbers. The program reads from main.tex the table of Proposition 12
and the remark after it, the constants of Lemmas 13 and 14 and of
Proposition 15, the constant in (1) and the bounds that Section 8 quotes from
the note in anc/second. It stops with an error if one of them disagrees with
the computation or with the note, or if main.tex, the note, the grid file of
the second argument or the log of the other program differs from the
distributed file. Statements that are not numerical comparisons, and the
decimal approximations marked as numerical in Sections 8 and 9, are covered
by the digest only.
"""
from fractions import Fraction as Fr
from hashlib import sha256
from math import comb, factorial, isqrt
from pathlib import Path
import json
import re
import sys

if __name__ == "__main__" and len(sys.argv) != 1:
    raise SystemExit("usage: python3 anc/replay.py")

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "main.tex"
SOURCE_SHA256 = "eb2d632d79c46984ea87cef3978168d934250ef911865acc8765181812ced356"
GRIDS = HERE / "second" / "certificate_d4_60.json"
GRIDS_SHA256 = "31a0420bf09831197df73bcc4fb9d45655156fa721ab6c73c33d343f1c0c8617"
NOTE = HERE / "second" / "second_verification.tex"
NOTE_SHA256 = "31afae54ac8da22a5020ab34eb7f8733ade0da116bf8af5852880dc9ff7dc56e"
OTHER_LOG = HERE / "other_implementation" / "packing_monotonicity.log"
OTHER_LOG_SHA256 = "243239b9481378ae89b8142ab62e05bf5ae950f65c3cf8de26dbcb85d67936ee"
N = 0


def require(condition, name):
    global N
    if not condition:
        raise ValueError(name)
    N += 1


def read_source():
    raw = SOURCE.read_bytes()
    s = raw.decode("ascii")
    require(b"\r" not in raw and raw.endswith(b"\n"), "LF text required")
    require(chr(59) not in s, "unexpected punctuation")
    require(sha256(raw).hexdigest() == SOURCE_SHA256, "main.tex differs from the distributed text")
    return s.split("\n"), " ".join(s.split())


def unique(text, pattern):
    found = re.findall(pattern, text)
    require(len(found) == 1, "missing or ambiguous expression " + pattern)
    return found[0]


def dec(string):
    return Fr(string)


# ---------------------------------------------------------------- moments, equation (4)
def next_level(prev, j, K):
    """mu_{j,i} = E Y_j^i for 0 <= i <= K from mu_{j-1,.}"""
    jj = j * j
    pw = [1]
    for _ in range(K):
        pw.append(pw[-1] * (jj - 1))
    out = []
    row = [1]
    for i in range(K + 1):
        if i:
            row = [1] + [row[t] + row[t + 1] for t in range(i - 1)] + [1]
        total = Fr(0)
        for l in range(i + 1):
            total += prev[l] * (row[l] * pw[l])
        out.append(total * Fr(j, (j + 2 * i) * jj ** i))
    return out


def horner2(co, x):
    """value and derivative of sum co[i] x^i"""
    val = Fr(0)
    der = Fr(0)
    for c in reversed(co):
        der = der * x + val
        val = val * x + c
    return val, der


# ---------------------------------------------------------------- the bounds of Section 5
def lambda_lower(d):
    """the rational lower bound for Lambda_d defined after Lemma 10"""
    n = d + 1
    z1 = Fr(d - 1, n * n)
    z2 = z1 * (1 + Fr(4 * d * d, (d - 1) * (d + 2) * (d + 3)))
    v = (1 + z2) ** d
    up = Fr(1 + isqrt(10 ** 24 * v.numerator // v.denominator), 10 ** 12)
    require(up * up >= v and z1 <= z2, "rounding of the half power")
    return d * z1 / ((1 + z2) * (1 + (1 - z1 / z2) * (up - 1)))


def beta_sum_1(alpha, omega, i):
    """sum over l >= i of l (alpha)_l/(omega)_l, first formula of Lemma 8"""
    require(omega - alpha > 2, "Lemma 8 needs omega - alpha > 2")
    r = Fr(1)
    for t in range(i):
        r *= (alpha + t) / (omega + t)
    return r * (omega + i - 1) / (omega - alpha - 1) * (i + (alpha + i) / (omega - alpha - 2))


def beta_sum_2(alpha, omega, i):
    """sum over l >= i of l (l+1) (alpha)_l/(omega)_l, second formula of Lemma 8"""
    require(omega - alpha > 3, "Lemma 8 needs omega - alpha > 3")
    r = Fr(1)
    for t in range(i):
        r *= (alpha + t) / (omega + t)
    g = omega - alpha
    return r * (omega + i - 1) / (g - 1) * (i * (i + 1) + 2 * (i + 1) * (alpha + i) / (g - 2)
                                            + 2 * (alpha + i) * (alpha + i + 1) / ((g - 2) * (g - 3)))


def theta(d, K, s, half_rising_over_factorial):
    """theta' of Lemma 11 if s is None, otherwise theta''(s)"""
    n = d + 1
    U = 2 * beta_sum_1(Fr(n, 2), Fr(n), K + 1)
    if s is None:
        return n * Fr(d, n) ** d * U
    kappa = s * (2 * K + 2 + n) / (2 * K + 2)
    require(0 < s < 1 and kappa < 1, "theta'' needs kappa < 1")
    return (n * (Fr(d) / (2 * (1 + d * s))) ** d * U
            + (2 * K + n) * half_rising_over_factorial * s ** (K + 1) / (1 - kappa))


def fine_grid():
    ends = [1 - Fr(1, 2 ** j) for j in range(13)] + [Fr(1)]
    return [x + (z - x) * t / 4 for x, z in zip(ends, ends[1:]) for t in range(4)] + [Fr(1)]


def coarse_grid():
    return [1 - Fr(1, 2 ** j) for j in range(13)] + [Fr(1)]


def smallest_D(d, mu, K, s, grid):
    """the smallest D(v,w) over consecutive grid points, its interval, and the bound for G(1)"""
    n = d + 1
    a = [Fr(1)]
    for i in range(1, K + 1):
        a.append(a[-1] * Fr(2 * i - 1, d + 2 * i))
    b = [Fr(1)]
    f = Fr(1)
    for i in range(1, K + 1):
        f *= Fr(n + 2 * i - 2, 2 * i)
        b.append(f * mu[i])
    th = theta(d, K, s, f)
    lam = lambda_lower(d)
    worst = None
    for v, w in zip(grid, grid[1:]):
        m = 2 * d - (d - 1) * v
        y = n * v / m
        A, dA = horner2(a, y)
        lower = lam + Fr(d - 1) / m + Fr(2 * d * n) / m ** 2 * (2 * dA / A)
        B, dB = horner2(b, w)
        upper = (2 * dB + th * w ** K) / B
        if worst is None or lower - upper < worst[0]:
            worst = (lower - upper, v, w)
    B1, dB1 = horner2(b, Fr(1))
    return worst, (2 * dB1 + th) / B1


# ---------------------------------------------------------------- polynomials with rational coefficients
def padd(p, q):
    m = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(m)]


def pmul(p, q):
    out = [Fr(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x * y
    return out


def plin(shifts):
    out = [Fr(1)]
    for s in shifts:
        out = pmul(out, [Fr(s), Fr(1)])
    return out


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def partitions(k, largest=None):
    largest = k if largest is None else largest
    if k == 0:
        yield []
        return
    for first in range(min(k, largest), 0, -1):
        for rest in partitions(k - first, first):
            yield [first] + rest


def symbolic_F(top, bound):
    """the polynomial F of Lemma 13, built from Dirichlet moments as in its proof"""
    ES = []
    for h in range(top + 1):
        total = [Fr(0)]
        for lam in partitions(h):
            c = Fr(factorial(h))
            for part in lam:
                c = c * factorial(2 * part) / factorial(part)
            for part in set(lam):
                c /= factorial(lam.count(part))
            total = padd(total, [c * x for x in plin([-t for t in range(len(lam))])])
        ES.append(trim(total))
        require(len(ES[-1]) - 1 <= h, "degree of (n)_{2h} E S^h")
    F = [bound * x for x in pmul(plin([-1] * top), plin([1 + 2 * j for j in range(top)]))]
    for i in range(1, top + 1):
        Ni = [Fr(0)]
        for h in range(i + 1):
            term = pmul(pmul([Fr(0)] * h + [Fr(1)], ES[h]), plin(range(2 * h, 2 * i)))
            Ni = padd(Ni, [Fr((-1) ** (i - h) * comb(i, h)) * x for x in term])
        Ni = trim(Ni)
        require(len(Ni) - 1 <= 2 * i, "degree of N_i")
        term = pmul(pmul(Ni, plin([-1] * (top - i))), plin([1 + 2 * l for l in range(i, top)]))
        F = padd(F, [-Fr(2 * i, factorial(i) * 2 ** i) * x for x in term])
    return trim(F)


def shifted_from_values(vals):
    """coefficients in powers of s of the polynomial of degree < len(vals) taking the given values at s = 0, 1, ..."""
    diffs = []
    w = list(vals)
    while w:
        diffs.append(w[0])
        w = [z - x for x, z in zip(w, w[1:])]
    total = [Fr(0)]
    basis = [Fr(1)]
    for j, dj in enumerate(diffs):
        total = padd(total, [dj * x for x in basis])
        basis = [x / (j + 1) for x in pmul(basis, [Fr(-j), Fr(1)])]
    return diffs, total


def floor4(q):
    return (q.numerator * 10 ** 4) // q.denominator


def ceil4(q):
    return -((-q.numerator * 10 ** 4) // q.denominator)


# ---------------------------------------------------------------- main
def main():
    lines, text = read_source()

    # moments to order 192 for j <= 6, to order 64 for j <= 63, to order 20 for j <= 104
    levels = {}
    prev = [Fr(1)] + [Fr(0)] * 192
    for j in range(1, 105):
        K = 192 if j <= 6 else (64 if j <= 63 else 20)
        prev = next_level(prev, j, K)
        require(prev[1] == Fr(1, j + 2), "Lemma 7 (b), mean")
        require(prev[2] - prev[1] ** 2 == Fr(4 * (j + 1) ** 2, j * (j + 2) ** 2 * (j + 3) * (j + 4)),
                "Lemma 7 (b), variance")
        levels[j] = prev

    # ---- Proposition 12: the table is read from main.tex
    unique(text, r"D\(v,w\)>\\frac3\{125\}")
    require(text.count(r"\frac3{125}") == 3, "occurrences of 3/125")
    threshold = Fr(3, 125)
    unique(text, r"Let \$4\\le d\\le63\$, and choose")
    unique(text, r"replaced by \$10\^\{-12\}\\big\(1\+\\lfloor\(10\^\{24\}\(1\+z_2\)\^d\)\^\{1/2\}\\rfloor\\big\)\$")
    unique(text, r"\$\[1-2\^\{-j\},1-2\^\{-j-1\}\]\$, \$0\\le j\\le11\$, and \$\[1-2\^\{-12\},1\]\$ into four equal parts")
    rows = []
    for ln in lines:
        mt = re.match(r"^(\d+)(?:--(\d+))?&(\d+)&\$(.*?)\$&\$(.*?)\$&(0\.\d{4})&(\d\.\d{4})\\\\$", ln)
        if mt:
            lo = int(mt.group(1))
            hi = int(mt.group(2)) if mt.group(2) else lo
            th = mt.group(4)
            if th == r"\theta'":
                s = None
            else:
                fr = re.fullmatch(r"\\theta''\(\\frac(?:\{(\d+)\}|(\d))(?:\{(\d+)\}|(\d))\)", th)
                require(fr is not None, "unreadable theta in the table")
                s = Fr(int(fr.group(1) or fr.group(2)), int(fr.group(3) or fr.group(4)))
            grid_name = mt.group(5)
            require(grid_name in (r"\mathcal G", r"\{0,1\}"), "unreadable grid in the table")
            rows.append((lo, hi, int(mt.group(3)), s, grid_name, mt.group(6), mt.group(7)))
    require(len(rows) == 5, "the table has five rows")
    covered = [d for lo, hi, *_ in rows for d in range(lo, hi + 1)]
    require(covered == list(range(4, 64)), "the table covers 4..63 once")
    G = fine_grid()
    require(len(G) == 53, "the grid has 53 points")
    unique(text, r"be the set of \$53\$ points")
    six = {}
    where_ok = True
    print("Proposition 12")
    for lo, hi, K, s, grid_name, pmin, pg1 in rows:
        grid = G if grid_name == r"\mathcal G" else [Fr(0), Fr(1)]
        row_min = None
        row_g1 = None
        for d in range(lo, hi + 1):
            worst, g1 = smallest_D(d, levels[d][:K + 1], K, s, grid)
            require(worst[0] > threshold, "D(v,w) > 3/125 fails at d = %d" % d)
            six[d] = worst[0].numerator * 10 ** 6 // worst[0].denominator
            expected = (Fr(3, 8), Fr(1, 2)) if d in (4, 5) else (grid[0], grid[1])
            where_ok = where_ok and (worst[1], worst[2]) == expected
            if row_min is None or worst[0] < row_min[0]:
                row_min = (worst[0], d)
            if row_g1 is None or g1 > row_g1[0]:
                row_g1 = (g1, d)
        require(floor4(row_min[0]) == dec(pmin) * 10 ** 4, "printed smallest D in row %d" % lo)
        require(ceil4(row_g1[0]) == dec(pg1) * 10 ** 4, "printed bound for G(1) in row %d" % lo)
        if hi > lo:
            require(row_min[1] == row_g1[1] == (7 if lo == 7 else 14), "worst dimension of row %d" % lo)
        print("  d = %2d..%2d  K = %3d  smallest D = 0.%04d...  bound for G(1) = %d.%04d"
              % (lo, hi, K, floor4(row_min[0]), *divmod(ceil4(row_g1[0]), 10 ** 4)))
    unique(text, r"attained at \$d=7\$ and \$d=14\$")
    unique(text, r"occurs on \$\[\\frac38,\\frac12\]\$ for \$d=4,5\$ and on the first interval otherwise")
    unique(text, r"The last two columns round the minimum of \$D\$ down and "
                 r"\$\(2\\cB_K'\(1\)\+\\theta\)/\\cB_K\(1\)\$ up to four decimal places")
    require(where_ok, "location of the smallest value")
    # the remark after the proposition
    unique(text, r"For \$d=13\$ the single interval \$\[0,1\]\$ with \$\\theta'\$ gives a negative value")
    unique(text, r"For \$d=4\$ each of three changes alone gives a negative value")
    require(smallest_D(13, levels[13][:65], 64, None, [Fr(0), Fr(1)])[0][0] < 0, "remark, d = 13")
    unique(text, r"The three changes are \$K=64\$ in place of \$192\$, the bound \$\\theta'\$ in place of "
                 r"\$\\theta''\(\\frac\{17\}\{20\}\)\$, and the grid of the \$14\$ points \$1-2\^\{-j\}\$, "
                 r"\$0\\le j\\le12\$, and \$1\$ in place of \$\\mathcal G\$")
    require(smallest_D(4, levels[4][:65], 64, Fr(17, 20), G)[0][0] < 0, "remark, K = 64")
    require(smallest_D(4, levels[4], 192, None, G)[0][0] < 0, "remark, theta'")
    require(len(coarse_grid()) == 14 and smallest_D(4, levels[4], 192, Fr(17, 20), coarse_grid())[0][0] < 0,
            "remark, 14 points")
    print("  all 60 dimensions exceed 3/125, the remark after the proposition holds")
    # the other program prints the same six digits
    log_raw = OTHER_LOG.read_bytes()
    require(sha256(log_raw).hexdigest() == OTHER_LOG_SHA256, "the log of the other program differs from the distributed one")
    logged = {int(a): int(b) for a, b in
              re.findall(r"d=\s*(\d+) K=\s*\d+ intervals=\s*\d+ gap >\s*(\d+)/10\^6", log_raw.decode("ascii"))}
    require(logged == six, "six digits of other_implementation/packing_monotonicity.log")

    # ---- Section 7
    print("Section 7")
    unique(text, r"\\sum_\{i=1\}\^\{20\}2i\\,b_i<\\frac\{19\}\{10\}")
    bound = Fr(19, 10)
    require(len(re.findall(r"For every integer \$n\\ge65\$", text)) == 2, "the range of Lemmas 13 and 14")
    unique(text, r"F\(n\)=\\Big\(\\frac\{19\}\{10\}-\\sum_\{i=1\}\^\{20\}2i\\,b_i\\Big\)\(n-1\)\^\{20\} "
                 r"\\prod_\{l=0\}\^\{19\}\(n\+1\+2l\)")
    unique(text, r"is a polynomial in \$n\$ of degree at most \$40\$")
    unique(text, r"its values at \$n=65,\\ldots,105\$")
    unique(text, r"All \$41\$ coefficients of \$F\(65\+s\)\$")
    unique(text, r"of orders \$j=0,\\ldots,40\$ are positive")
    unique(text, r"Hence \$F\(n\)>0\$ for every \$n\\ge65\$")
    unique(text, r"F\(65\+t\)=\\sum_\{j=0\}\^\{40\}\\binom tj\\Delta\^jF\(65\)\$ for integers \$t\\ge0\$")
    vals = []
    sums = []
    for n in range(65, 106):
        d = n - 1
        f = Fr(1)
        S = Fr(0)
        for i in range(1, 21):
            f *= Fr(n + 2 * i - 2, 2 * i)
            S += 2 * i * f * levels[d][i]
        v = (bound - S) * d ** 20
        for j in range(20):
            v *= (n + 1 + 2 * j)
        vals.append(v)
        sums.append(S)
    diffs, shifted = shifted_from_values(vals)
    require(len(shifted) == 41 and all(x > 0 for x in shifted), "coefficients of F(65+s)")
    require(len(diffs) == 41 and all(x > 0 for x in diffs), "forward differences of F at 65")
    F = symbolic_F(20, bound)
    require(len(F) - 1 == 40, "degree of F")
    unique(text, r"The polynomial \$F\$ has degree \$40\$ with leading coefficient")
    again = [Fr(0)]
    for c in reversed(F):
        again = padd(pmul(again, [Fr(65), Fr(1)]), [c])
    require(trim(again) == shifted, "F from Dirichlet moments against F from its values")
    limit = sum(Fr(1, 2 ** t * factorial(t)) for t in range(20))
    require(F[-1] == bound - limit, "leading coefficient of F")
    lead = unique(text, r"\\frac\{19\}\{10\}-\\sum_\{t=0\}\^\{19\}2\^\{-t\}/t!=(\d\.\d{4})\\ldots")
    require(floor4(F[-1]) == dec(lead) * 10 ** 4, "printed leading coefficient")
    at65 = unique(text, r"equals \$(\d\.\d{4})\\ldots\$ at \$n=65\$")
    require(floor4(sums[0]) == dec(at65) * 10 ** 4, "printed value of the sum at 65")
    lim = unique(text, r"tends to \$\\sum_\{t=0\}\^\{19\}2\^\{-t\}/t!=(\d\.\d{4})\\ldots\$")
    require(floor4(limit) == dec(lim) * 10 ** 4, "printed limit of the sum")
    print("  Lemma 13: all 41 coefficients of F(65+s) and all 41 forward differences are positive")
    unique(text, r"\\sum_\{i>20\}2i\\,b_i<\\frac1\{50\}")
    tail = Fr(66, 65) * 2 * beta_sum_2(Fr(65, 2), Fr(66), 21)
    unique(text, r"with \$\\alpha=\\frac\{65\}2\$, \$\\omega=66\$ and \$i=21\$")
    require(len(re.findall(r"\$\\frac\{66\}\{65\}\$ times its value at \$n=65\$", text)) == 2, "the factor 66/65 in Lemma 14")
    unique(text, r"\\le\\frac\{66\}\{65\}\\sum_\{i\\ge21\}2i\(i\+1\) \\frac\{\(65/2\)_i\}\{\(66\)_i\}")
    ptail = dec(unique(text, r"\\frac\{\(65/2\)_i\}\{\(66\)_i\}<(0\.\d{5}) \."))
    require(tail < ptail < Fr(1, 50) and ptail - tail < Fr(1, 10 ** 5), "printed tail bound")
    print("  Lemma 14: the tail bound is below the printed constant and below 1/50")
    two_b = dec(unique(text, r"\$2\\cB'\(1\)<(\d\.\d+)\$"))
    require(two_b == bound + Fr(1, 50), "printed bound for 2 B'(1)")
    g_one = dec(unique(text, r"\$G\(1\)<(\d\.\d{4})\$"))
    exact_g = two_b / (1 + Fr(65, 132))
    require(exact_g < g_one and g_one - exact_g < Fr(1, 10 ** 4), "printed bound for G(1)")
    lam64 = dec(unique(text, r"exceeds \$(0\.\d{4})\$ at \$d=64\$"))
    exact_l = Fr(64 * 63, 65 ** 2) / ((1 + (1 + Fr(4, 64)) / 64) * (1 + Fr(4, 64)))
    require(lam64 < exact_l and exact_l - lam64 < Fr(1, 10 ** 4), "printed bound for Lambda_64")
    unique(text, r"\$\(1\+z_2\)\^\{d/2\}\\le\\exp\(\\frac12\+\\frac2d\)<2\$")
    t = Fr(1, 2) + Fr(2, 64)
    require(sum(t ** k / factorial(k) for k in range(8)) + t ** 8 / (factorial(8) * (1 - t)) < 2, "exp(1/2 + 2/64) < 2")
    a, b, c = unique(text, r"\$M\(x\)>(0\.\d{4})\+(0\.\d{4})-(\d\.\d{4})>\\frac7\{100\}\$")
    require(dec(b) == lam64 and dec(c) == g_one, "constants in the last line of Proposition 15")
    require(dec(a) < Fr(63, 128) and Fr(63, 128) - dec(a) < Fr(1, 10 ** 4), "printed lower bound for T_1(0)")
    require(dec(a) + dec(b) - dec(c) > Fr(7, 100), "final inequality of Proposition 15")
    unique(text, r"For \$d\\ge64\$ and \$0\\le x<1\$ we have \$M\(x\)>\\frac7\{100\}\$")
    unique(text, r"T_1\(0\)=\\frac\{d-1\}\{2d\}\\ge\\frac\{63\}\{128\}")
    unique(text, r"1\+\\frac n\{2\(n\+1\)\}\\ge1\+\\frac\{65\}\{132\}")
    require(Fr(63, 128) == Fr(64 - 1, 2 * 64) and Fr(65, 132) == Fr(65, 2 * 66), "the values at d = 64")
    print("  Proposition 15: %s + %s - %s exceeds 7/100" % (a, b, c))
    # closed forms of Lemma 8 as typed here, by term by term differences
    for n in (5, 6, 7, 20, 65):
        r = Fr(1)
        for i in range(1, 40):
            r *= (Fr(n, 2) + i - 1) / (n + i - 1)
            require(beta_sum_1(Fr(n, 2), Fr(n), i) - beta_sum_1(Fr(n, 2), Fr(n), i + 1) == i * r, "Lemma 8, first sum")
    r = Fr(1)
    for i in range(1, 60):
        r *= (Fr(65, 2) + i - 1) / (66 + i - 1)
        require(beta_sum_2(Fr(65, 2), Fr(66), i) - beta_sum_2(Fr(65, 2), Fr(66), i + 1) == i * (i + 1) * r,
                "Lemma 8, second sum")

    # ---- the statements of Section 1 and Section 8 that quote numbers
    unique(text, r"\\ge\\ \\frac3\{250\}")
    require(Fr(3, 250) * 2 == threshold and threshold < Fr(7, 100), "the constant in (1)")
    raw = GRIDS.read_bytes()
    require(sha256(raw).hexdigest() == GRIDS_SHA256, "the grid file differs from the distributed one")
    grids = json.loads(raw)
    require(sorted(map(int, grids)) == list(range(4, 61)), "the grid file covers 4..60")
    steps = sum(len(grids[str(d)]["steps"]) for d in range(4, 61))
    top_K = max(grids[str(d)]["K"] for d in range(4, 61))
    require(steps == int(unique(text, r"they have \$(\d+)\$ intervals in all")), "number of intervals in Section 8")
    require(top_K == int(unique(text, r"with \$K\$ up to \$(\d+)\$")), "largest K in Section 8")
    note_raw = NOTE.read_bytes()
    require(sha256(note_raw).hexdigest() == NOTE_SHA256, "the note differs from the distributed text")
    note_lines = note_raw.decode("ascii").split("\n")
    note = " ".join(note_raw.decode("ascii").split())
    require(len(re.findall(r"\\frac3\{50\}", text)) == 2 and len(re.findall(r"\\frac3\{100\}", text)) == 2,
            "occurrences of 3/50 and 3/100")
    unique(note, r"we have \$M\(x\)>\\frac3\{50\}\$")
    unique(text, r"on \$\[0,1\)\$ for every \$d\\ge4\$, which improves")
    require(len(re.findall(r"For \$4\\le d\\le60\$", text)) == 4, "the range 4..60 in Section 8")
    unique(note, r"For each \$4\\le d\\le60\$ there are")
    require(len(re.findall(r"For \$d\\ge61\$ it", text)) == 2, "the range d >= 61 in Section 8")
    unique(note, r"For \$d\\ge61\$ and \$0\\le x<1\$")
    unique(text, r"decisive for \$d=4\$ and \$d=5\$")
    require(Fr(3, 100) * 2 == Fr(3, 50), "the improved constant in (1)")
    second, first = unique(text, r"At \$d=4\$ the bound for \$G\(1\)\$ is \$(\d\.\d{4})\$, "
                                 r"against \$(\d\.\d{4})\$ in the table above")
    require(first == rows[0][6] and rows[0][0] == 4, "the bound for G(1) quoted from the table")
    require(("4&2048&15&0.0626&%s" % second) + chr(92) * 2 in note_lines, "the bound for G(1) quoted from the note")
    unique(text, r"which gives \$T_3\(0\)\\ge1-7\.4/d\$")
    unique(note, r"\$T_3\(0\)\\ge1-7\.4/d\$")
    quoted = unique(text, r"They give \$M\\ge(0\.\d+)-(\d+\.\d+)/d\$")
    require(quoted == unique(note, r"M\(x\)\\ge(0\.\d+)-\\frac\{(\d+\.\d+)\}\{d\}"), "the bound for d >= 61 quoted from the note")
    unique(text, r"\$\(j\+2\)\^i\\mu_\{j,i\}\\le1\+\\gamma_i/j\$ for \$j\\ge60\$ and \$2\\le i\\le14\$")
    unique(note, r"Put \$z_\{j,i\}=\(j\+2\)\^i\\mu_\{j,i\}\$")
    unique(note, r"For all \$j\\ge60\$ and \$2\\le i\\le14\$, \\\[ z_\{j,i\}\\le1\+\\frac\{\\gamma_i\}\{j\}\. \\\]")
    numbers = {}
    count = 0
    for found in re.finditer(r"\\begin\{(?:theorem|lemma|proposition|corollary)\}(?:\\label\{([^}]*)\})?", note):
        count += 1
        if found.group(1):
            numbers[found.group(1)] = count
    quoted = unique(text, r"\(Propositions~(\d+) and~(\d+) there\)")
    require((numbers.get("finite"), numbers.get("large")) == tuple(map(int, quoted)), "proposition numbers of the note")
    unique(text, r"scaled by \$2\^\{-384\}\$")
    unique(note, r"2\^\{-384\}")
    print("Sections 1 and 8: the constant in (1) and the numbers quoted from the note agree with it")
    print("ALL %d CHECKS PASSED" % N)


if __name__ == "__main__":
    main()
