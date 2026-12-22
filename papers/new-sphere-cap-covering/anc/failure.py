"""Rigorous arithmetic for Section 11 of main.tex.

Run with python3 -I -B anc/failure.py in the extracted source directory.
Only the Python standard library is used. Every real number is enclosed
by rational bounds, and the normal distribution function is enclosed at
dyadic nodes by its alternating Maclaurin series in fixed point with
directed rounding. The printed constants are read from main.tex and must
agree with the computation, and main.tex must be the distributed text.

The trapezoid rule on [a, b] with step h has error at most
(b - a) h^2 max|f''| / 12. For f = Phi^m (1 - Phi) with m >= 2,
f'' = -x phi Phi^(m-1) (m - (m+1) Phi) + phi^2 Phi^(m-2) (m(m-1) - m(m+1) Phi),
and |x phi(x)| <= phi(1) < 1/4, phi^2 <= 1/(2 pi), so |f''| <= 1/4 + m/pi.
For m = 1, f'' = -x phi (1 - 2 Phi) - 2 phi^2 and |f''| <= 1/4 + 1/pi.
"""

from fractions import Fraction as Q
from hashlib import sha256
from math import factorial, isqrt
from pathlib import Path
import re
import sys

SOURCE = Path(__file__).resolve().parents[1] / "main.tex"
SOURCE_SHA256 = "56b3df3a22f0b3ee9efe2a4d3221f4c281a4f523af3cb7ab6e2eb129ad95aaed"
COUNT = 0


def require(condition, message):
    global COUNT
    if not condition:
        raise ArithmeticError(message)
    COUNT += 1


def read_source():
    raw = SOURCE.read_bytes()
    text = raw.decode("ascii")
    require(b"\r" not in raw and raw.endswith(b"\n"), "LF text required")
    require(chr(59) not in text, "unexpected punctuation")
    return raw, " ".join(text.split()), "".join(text.split())


def unique(flat, pattern):
    found = re.findall(pattern, flat)
    require(len(found) == 1, "missing or ambiguous expression " + pattern)
    return found[0]


def decimal(intpart, frac):
    return Q(int(intpart + frac), 10 ** len(frac))


def truncation_ok(lo, hi, intpart, frac):
    v = decimal(intpart, frac)
    return v <= lo and hi < v + Q(1, 10 ** len(frac))


# ------------------------------------------------------------ constants

def atan_bounds(x, terms=60):
    """bounds for atan(x), 0 < x <= 1/2, from two consecutive partial sums"""
    require(0 < x <= Q(1, 2), "atan argument")
    s, t = Q(0), x
    for j in range(terms):
        s += (-1) ** j * t / (2 * j + 1)
        t *= x * x
    other = s + (-1) ** terms * t / (2 * terms + 1)
    return min(s, other), max(s, other)


def pi_bounds():
    a = atan_bounds(Q(1, 5))
    b = atan_bounds(Q(1, 239), 20)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


PI_LO, PI_HI = pi_bounds()
D = 2 ** 200


def sqrt_lo(y):
    j = isqrt(y.numerator * D * D // y.denominator)
    return Q(j, D)


def sqrt_hi(y):
    return sqrt_lo(y) + Q(1, D)


def exp_neg_hi(y):
    """upper bound for exp(-y), y >= 0"""
    s = sum(y ** k / factorial(k) for k in range(60))
    return 1 / s


C_LO = 1 / sqrt_hi(2 * PI_HI)          # bounds for phi(0) = 1/sqrt(2 pi)
C_HI = 1 / sqrt_lo(2 * PI_LO)


def phi_hi(x):
    return C_HI * exp_neg_hi(x * x / 2)


# --------------------------------------------- the normal distribution

P = 128
ONE = 1 << P
CL = (C_LO * ONE).numerator // (C_LO * ONE).denominator
CH = -((-(C_HI * ONE).numerator) // (C_HI * ONE).denominator)


def series_bounds(j, k):
    """integers lo <= 2^P int_0^x exp(-t^2/2) dt <= hi for x = j/2^k >= 0"""
    X = j << (P - k)
    X2 = X * X
    lo = hi = slo = shi = X
    m = 0
    while True:
        m += 1
        lo = ((lo * X2) >> (2 * P)) // (2 * m)
        hi = -((-(((hi * X2) >> (2 * P)) + 1)) // (2 * m))
        tlo = lo // (2 * m + 1)
        thi = -((-hi) // (2 * m + 1))
        if m % 2:
            slo -= thi
            shi -= tlo
        else:
            slo += tlo
            shi += thi
        if 2 * m > (X2 >> (2 * P)) + 2 and thi <= 1:
            return slo - thi - 1, shi + thi + 1


def Phi_fixed(j, k):
    """integers lo <= 2^P Phi(j/2^k) <= hi"""
    a, b = series_bounds(abs(j), k)
    a = max(a, 0)
    plo = (a * CL) >> P
    phi = ((b * CH) >> P) + 1
    half = ONE >> 1
    lo, hi = (half + plo, half + phi) if j >= 0 else (half - phi, half - plo)
    return max(lo, 0), min(hi, ONE)


def gap_brackets(k, left, right, orders):
    """Gap_n for n in orders: trapezoid sums of Phi^(n-1)(1-Phi) on [left, right], step 2^-k"""
    A, B = int(left * 2 ** k), int(right * 2 ** k)
    require(Q(A, 2 ** k) == left and Q(B, 2 ** k) == right, "nodes")
    sums = {n: [0, 0] for n in orders}
    for j in range(A, B + 1):
        lo, hi = Phi_fixed(j, k)
        w = 1 if j in (A, B) else 2
        for n in orders:
            m = n - 1
            sums[n][0] += w * ((lo ** m * (ONE - hi)) >> (m * P))
            sums[n][1] += w * (((hi ** m * (ONE - lo)) >> (m * P)) + 1)
    h = Q(1, 2 ** k)
    out = {}
    for n in orders:
        m = n - 1
        bound = Q(1, 4) + m / PI_LO if m >= 2 else Q(1, 4) + 1 / PI_LO
        err = (right - left) * h * h * bound / 12
        # tails: int_x^oo (1 - Phi) <= phi(x)/x^2 and Phi(-x) <= phi(x)/x for x > 0
        y = -left
        tail = phi_hi(right) / right ** 2 + (phi_hi(y) / y) ** (m - 1) * phi_hi(y) / y ** 2
        i_lo = h * Q(sums[n][0], 2 * ONE) - err
        i_hi = h * Q(sums[n][1], 2 * ONE) + err + tail
        out[n] = (n * sqrt_lo(2 * PI_LO * n * (n - 1)) * i_lo, n * sqrt_hi(2 * PI_HI * n * (n - 1)) * i_hi)
    return out


# ------------------------------------------------------------- checks

def check_regular(flat, tight):
    k = int(unique(flat, r"trapezoid sums with step \$2\^\{-(\d+)\}\$"))
    a1, a2, b1, b2 = unique(flat, r"on \$\[-(\d+)\.(\d+),(\d+)\.(\d+)\]\$ \(\\texttt\{anc/failure\.py\}\)")
    left, right = -decimal(a1, a2), decimal(b1, b2)
    require(Q(1, 4) + 5 / PI_LO < 2 and C_HI * exp_neg_hi(Q(1, 2)) < Q(1, 4), "second derivative bound")
    require(tight.count(r"thebound$1/4+5/\pi<2$forthesecondderivativesof$\Phi^4\bar\Phi$and$\Phi^5\bar\Phi$") == 1, "printed f'' bound")
    gaps = gap_brackets(k, left, right, (2, 3, 5, 6))
    # positive controls with known values
    require(gaps[2][0] < 4 < gaps[2][1], "control Gap_2 = 4")
    require(gaps[3][0] ** 2 < 27 < gaps[3][1] ** 2, "control Gap_3 = 3 sqrt 3")
    require(tight.count(r"$\Gap_2=4$,$\Gap_3=3\sqrt3$") == 1, "printed Gap_2, Gap_3")
    for n in (5, 6):
        lo, hi = unique(flat, r"\$?(\d+\.\d+)<\\Gap_%d<(\d+\.\d+)\$" % n)
        require(Q(lo) < gaps[n][0] and gaps[n][1] < Q(hi), ("printed Gap_%d" % n, float(gaps[n][0]), float(gaps[n][1])))
    require(gaps[6][0] > 8, "Gap_6 > 8")
    # monotonicity: (n+1)^3 - (n-1)(n+2)^2 = 3n + 5
    require(tight.count(r"\ge\frac{(n+1)^3}{(n-1)(n+2)^2}=1+\frac{3n+5}{(n-1)(n+2)^2}") == 1, "printed ratio")
    for n in range(2, 200):
        require((n + 1) ** 3 - (n - 1) * (n + 2) ** 2 == 3 * n + 5, "3n+5")
    return gaps


def check_example(flat, tight, gaps):
    h = Q(unique(flat, r"Let \$n=6\$, \$h=(\d+\.\d+)\\cdot10\^\{-3\}\$")) / 1000
    t = Q(unique(flat, r"\$t=(\d+\.\d+)\$, \$L=4\.4"))
    L = Q(unique(flat, r"\$L=(\d+\.\d+)\\cdot10\^4\$ and \$\\cot r=5")) * 10 ** 4
    kap = Q(unique(flat, r"and \$\\cot r=(\d+)\\cdot10\^\{-7\}\$ in the construction")) / 10 ** 7
    require(tight.count(r"example on $\Sph^5$ with $\cot r=5\cdot10^{-7}$".replace(" ", "")) == 1, "example radius in Section 1")
    for term in (r"f_1=\frac{(1,1/h)}{1-t},\qquad f_2=\frac{(-1,1/h)}{1-t},\qquad f_3=\left(0,-\frac1{th}\right),",
                 r"y_1=(-1,-th),\quad y_2=(1,-th),\quad y_3=(0,(1-t)h),",
                 r"(c_1,c_2,c_3)=\left(\frac{1-t}2,\frac{1-t}2,t\right).",
                 r"\left(\cos r,\ \frac{\sin r}L\,f_j,\ \pm\sin r\,s_j\,e_j\right),",
                 r"s_j=\left(1-\frac{|f_j|^2}{L^2}\right)^{1/2},\qquad j=1,2,3,",
                 r"R_j=\frac{n_j-1}{c_js_j},", r"and $R_j=1/(c_js_j)$.",
                 r"\Gap(P_L)\le4\sum_j\nu_jR_j+\sum_j\sum_{j'\ne j}\frac{R_j^2}{2L|y_{j'}-y_j|},",
                 r"\EE M_1^+\le L\phi(0)\sum_j|y_j|+2\phi(0)\sum_jR_j.",
                 r"\frac\pi\kappa(\Psi_G-n)\le\frac{\Gap(P)}{1-2\kappa\phi(0)\EE M_1^+}.",
                 r"$\nu_1=\nu_2=1/2-\arctan(h)/(2\pi)$and$\nu_3=\arctan(h)/\pi$"):
        require(tight.count(term.replace(" ", "")) == 1, ("display in main.tex", term))
    c = [(1 - t) / 2, (1 - t) / 2, t]
    y = [(Q(-1), -t * h), (Q(1), -t * h), (Q(0), (1 - t) * h)]
    f = [(1 / (1 - t), 1 / ((1 - t) * h)), (-1 / (1 - t), 1 / ((1 - t) * h)), (Q(0), -1 / (t * h))]
    dot = lambda u, v: u[0] * v[0] + u[1] * v[1]
    require(sum(c) == 1 and min(c) > 0, "weights")
    require(sum(c[j] * y[j][0] for j in range(3)) == 0 and sum(c[j] * y[j][1] for j in range(3)) == 0, "0 = sum c_j y_j")
    for j in range(3):
        for i in range(3):
            require(dot(f[j], y[i]) == (1 if i != j else 1 - 1 / c[j]), "f_j . y_i")
    require(sum(c[j] * f[j][0] for j in range(3)) == 0 and sum(c[j] * f[j][1] for j in range(3)) == 0, "sum c_j f_j = 0")
    nf2 = [dot(v, v) for v in f]
    require(max(nf2) < L * L, "L > |f_j|")
    s2 = [1 - v / L ** 2 for v in nf2]
    R_lo = [1 / (c[j] * sqrt_hi(s2[j])) for j in range(3)]
    R_hi = [1 / (c[j] * sqrt_lo(s2[j])) for j in range(3)]
    i1, f1, i3, f3 = unique(flat, r"\$R_1=R_2=(\d+)\.(\d+)\\ldots\$ and \$R_3=(\d+)\.(\d+)\\ldots\$")
    require(R_lo[0] == R_lo[1] and truncation_ok(R_lo[0], R_hi[0], i1, f1) and truncation_ok(R_lo[2], R_hi[2], i3, f3), "R_j")
    # angles of the triangle: tan = h at y_1 and y_2
    e21 = (y[1][0] - y[0][0], y[1][1] - y[0][1])
    e31 = (y[2][0] - y[0][0], y[2][1] - y[0][1])
    require(e21[1] == 0 and e21[0] > 0 and e31[1] / e31[0] == h, "angle arctan h at y_1")
    at_lo, at_hi = atan_bounds(h)
    nu_hi = [Q(1, 2) - at_lo / (2 * PI_HI), Q(1, 2) - at_lo / (2 * PI_HI), at_hi / PI_LO]
    dist_lo = {}
    for i in range(3):
        for j in range(3):
            if i != j:
                dx, dy = y[i][0] - y[j][0], y[i][1] - y[j][1]
                dist_lo[i, j] = sqrt_lo(dx * dx + dy * dy)
    gap_hi = 4 * sum(nu_hi[j] * R_hi[j] for j in range(3)) + sum(
        R_hi[j] ** 2 / (2 * L * dist_lo[i, j]) for j in range(3) for i in range(3) if i != j)
    em_hi = L * C_HI * sum(sqrt_hi(v[0] ** 2 + v[1] ** 2) for v in y) + 2 * C_HI * sum(R_hi)
    den = 1 - 2 * kap * C_HI * em_hi
    require(den > 0, "condition of (29)")
    upper = gap_hi / den
    g = Q(unique(flat, r"Lemma~\\ref\{l:pairs\} gives \$\\Gap\(P_L\)<(\d+\.\d+)\$"))
    e = Q(unique(flat, r"and \$\\EE M_1\^\+<(\d+\.\d+)\$, and~\\eqref\{e:upper\}"))
    require(gap_hi < g and em_hi < e, "printed bounds of Lemma 18")
    require(g / (1 - 2 * kap * C_HI * e) < Q(84685, 10000), "printed bounds give the first inequality")
    b1, b2, d = map(Q, unique(flat, r"\(\\Psi_G-6\)<(\d+\.\d+)<(\d+\.\d+)<\\frac\\pi\\kappa\(\\Psi_\*-(\d+)\)"))
    require(d == 6 and upper < b1 < b2, "the violating simplex")
    # the regular simplex: Gap_6 - sqrt(2 pi) d^3 (1 + d(d+2)) kappa^2 with d = 5
    dd = 5
    corr = sqrt_hi(2 * PI_HI) * dd ** 3 * (1 + dd * (dd + 2)) * kap ** 2
    require(dd ** 3 == 125 and 1 + dd * (dd + 2) == 36, "125 and 36")
    require(tight.count(r"since$\sqrt{2\pi}\cdot125\cdot36\,\kappa^2<10^{-8}$") == 1 and corr < Q(1, 10 ** 8), "correction term")
    require(gaps[6][0] - Q(1, 10 ** 8) > b2, "the regular simplex")
    return float(upper), float(gaps[6][0] - corr)


def check_dimension_four(flat, tight, gaps):
    a, b = unique(flat, r"\\ge\\frac\{\(2\+3\^\{3/4\}\)\^2\}2>(\d+)\.(\d+)>\\Gap_5")
    bound = decimal(a, b)
    # 3^(3/4) > z  iff  27 > z^4
    z = Q(2279, 1000)
    require(z ** 4 < 27 and (2 + z) ** 2 / 2 > bound, "(2 + 3^(3/4))^2/2")
    require(bound > gaps[5][1], "bound exceeds Gap_5")
    require(tight.count(r"\frac12\left(\frac4{c_1}+\frac{3\sqrt3}{c_2}\right)") == 1, "printed limit")


def run():
    raw, flat, tight = read_source()
    require(Q(314159, 100000) < PI_LO < PI_HI < Q(314160, 100000), "pi")
    gaps = check_regular(flat, tight)
    upper, regular = check_example(flat, tight, gaps)
    check_dimension_four(flat, tight, gaps)
    # an arbitrary edit of main.tex deliberately invalidates this release
    require(sha256(raw).hexdigest() == SOURCE_SHA256, "main.tex differs from the distributed text")
    for n in (2, 3, 5, 6):
        print("Gap_%d in [%.9f, %.9f]" % (n, float(gaps[n][0]), float(gaps[n][1])))
    print("Example on S^5: (pi/kappa)(Psi_G - 6) <= %.8f, (pi/kappa)(Psi_* - 6) >= %.8f" % (upper, regular))
    print("PASS -", COUNT, "rigorous assertions and source agreement")


if __name__ == "__main__":
    try:
        run()
    except (ArithmeticError, ValueError, OSError, IndexError, ZeroDivisionError) as exc:
        print("FAIL -", exc, file=sys.stderr)
        sys.exit(1)
