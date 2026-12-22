"""Exact arithmetic for Sections 6 to 10 of main.tex.

Run with python3 -I -B anc/replay.py in the extracted source directory.
Only the Python standard library is used. All operations are exact.
The printed constants are read from main.tex and must agree with the
computation, and main.tex must be the distributed text.
"""

from fractions import Fraction as Q
from hashlib import sha256
from math import factorial, isqrt
from pathlib import Path
import random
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


# ---------------------------------------------------------------- source

def read_source():
    raw = SOURCE.read_bytes()
    text = raw.decode("ascii")
    require(b"\r" not in raw and raw.endswith(b"\n"), "LF text required")
    require(chr(59) not in text, "unexpected punctuation")
    return raw, text, " ".join(text.split()), "".join(text.split())


def unique(flat, pattern):
    found = re.findall(pattern, flat)
    require(len(found) == 1, "missing or ambiguous expression " + pattern)
    return found[0]


def decimal(intpart, frac):
    return Q(int(intpart + frac), 10 ** len(frac))


def truncation_ok(lo, hi, intpart, frac):
    """the printed digits are a truncation of every number in [lo, hi]"""
    v = decimal(intpart, frac)
    return v <= lo and hi < v + Q(1, 10 ** len(frac))


# ------------------------------------------- Sections 6 to 8 (earlier text)

PRINTED = (
    (171, 1484, 2713, 22826, 196776, 509380, 400830),
    (49, 1299, 8288, 16356, 10368),
)


def cleared_differences(d):
    """Evaluate the two scaled differences of Section 8."""
    n = d + 1
    ell = Q(7, 12)
    require(ell == 1 - Q(5, 12), "ell")
    x = (d*d + 7*d - 6) / (2*ell*n*(d + 3))
    y = d*(d - 1) / (2*ell*n*n)
    f = Q(d*d*(d + 2)*(d + 4), n**4)
    require(x - y == (3*d*d + 2*d - 3)/(ell*n*n*(d + 3)), "x - y")
    require(1 - x == Q((d - 7)**2 + 8, 7*n*(d + 3)), "1 - X_0")
    ez = Q(2, n) - Q(1, d)
    ez2 = Q(4*(d + 5), n*(n + 1)*(n + 2)) - Q(4, n*d) + Q(1, d*d)
    eta = ell*n/d
    nu = Q(d, 2)
    require(x == (nu + 1)*ez2/(eta*ez) and y == nu*ez/eta, "x, y")
    s = 1 - ell
    c = nu / ((s*n/d)*eta*n)
    k = Q(n*d, 4*(n + 1)*(n + 3)) / ell**2
    require(c/k == 2*ell/s*f, "C/kappa without the exponential")
    first = Q(19, 10)*f - (1 + x - y + Q(3, 4)*x*x)
    second = Q(19, 20)*f*(1 + Q(n, 12*d)) - (1 + (d - 1)/(ell*n*n))
    return (490*n**4*(d + 3)**2*first, 1680*n**4*second)


def coefficients(values):
    """Newton interpolation at j = 0, 1, ... in ascending powers of j."""
    result = [Q(0)] * len(values)
    falling = [1]
    for k in range(len(values)):
        for i, c in enumerate(falling):
            result[i] += c*values[0]/factorial(k)
        values = [b - a for a, b in zip(values, values[1:])]
        falling = [a - k*b for a, b in zip([0] + falling, falling + [0])]
    return result


def check_threshold():
    """Bracket the crossing in the last paragraph of Section 8."""
    for side, s in enumerate((Q(4257, 10000), Q(4258, 10000))):
        u = s/(2*(1 - s))
        lower = sum(u**i/factorial(i) for i in range(6))
        upper = lower + u**6/(factorial(6)*(1 - u/7))
        factor = (1 - s)/s * (1 + (1 - 2*s)/2)
        if side == 0:
            require(factor > upper, "lower endpoint of crossing")
        else:
            require(factor < lower, "upper endpoint of crossing")


def tex_polynomial(coeff):
    powers = range(len(coeff) - 1, -1, -1)
    return "+".join(str(c) + (f"j^{i}" if i > 1 else "j" if i else "")
                    for c, i in zip(coeff, powers))


DISPLAYS = (
    r"\frac{d^2+7d-6}{2\ell n(d+3)}", r"\frac{d(d-1)}{2\ell n^2}",
    r"F=\frac{d^2(d+2)(d+4)}{n^4}", r"2\frac\ell s\,e^{-s/(2\ell)}F>\frac{19}{10}F",
    r"\ell/s\ge7/5", r"s/(2\ell)\le5/14", r"e^u\le1+u+3u^2/4", r"$28/19$",
    r"x-y=\frac{3d^2+2d-3}{\ell n^2(d+3)}", r"1-X_0=\frac{(d-7)^2+8}{7n(d+3)}",
    r"\frac{19}{10}F&>1+X_0-Y_0+\frac34X_0^2",
    r"\frac{19}{20}F\left(1+\frac{n}{12d}\right)&>1+\frac{12(d-1)}{7n^2}",
    r"$490n^4(d+3)^2$", r"$1680n^4$", r"$0.4257$ and $0.4258$", r"include$s=5/12$",
    r"replaced by $7/12$", r"values at $7/12$", r"since $e-2<3/4$", r"At $u=5/14$",
    r"\kappa=\frac{nd}{4(n+1)(n+3)\ell^2}\exp\left(\frac{s}{2\ell}\right)",
    r"\frac{B(G)}{B_*}\le 1+\kappa(\sigma^2+2d\rho^2)", r"\frac{p(p+1)}2\ell^{-p-2}X^2",
    r"\EE X^2=\frac{4|U\one|^2+2\|U\|_F^2}{n(n+1)(n+2)(n+3)}",
    r"\EE\prod_{j=1}^n\lambda_j^{k_j}=\frac{(n-1)!\prod_j k_j!}{(n-1+k)!}",
    r"\EE|\lambda|^2=2/(n+1)", r"b=\sum_{j=1}^d\beta_j^2,\quad z=b-\frac1d",
    r"\alpha=\frac{db-1}{d-1},\quad \eta=a+\frac1d=\frac{\ell n}{d}",
    r"\overline{(R_i-M)^2}=\alpha\sigma^2+(1-\alpha)\rho^2",
    r"&\ge\alpha\sigma^2+(1-\alpha+1/12)\rho^2",
    r"\frac{\alpha\sigma^2+(1-\alpha+1/12)\rho^2}{1+z/\eta}",
    r"x&=\frac{(\nu+1)\EE z^2}{\eta\,\EE z}", r"\EE b=\frac2n",
    r"\EE b^2=\frac{4(d+5)}{(d+1)(d+2)(d+3)}", r"\EE z=\frac{d-1}{dn}", r"\EE\alpha=\frac1n",
    r"C&=\frac{\nu}{(1-a)\eta n}", r"\frac{C}{e^x-y}\sigma^2",
    r"\frac{C(d+n/12)}{1+(d-1)/(\ell n^2)}\rho^2",
    r"=\frac{d+n/12}{n(1+(d-1)/(\ell n^2))}", r"$(1-2s)\rho^2/2\ge\rho^2/12$",
    r"$b_s=(1-2s)/2$", r"=\frac{1-s}{s}(1+b_s)\exp\left(-\frac{s}{2(1-s)}\right)",
    r"its sum through degree five", r"$u^6/(6!(1-u/7))$", r"$s=0.4258$",
    r"Since $\ell\ge7/12$, both $x$ and $x-y$", r"\frac34X_0^2\ \ge e^x-y,",
    r"\frac{12(d-1)}{7n^2}\ \ge 1+\frac{d-1}{\ell n^2}.", r"in $j=d-2$",
    r"The choice $5/12$", r"For $0<s<1/2$ keep", r"in place of $1/12$",
    r"\lim_{d\to\infty}\frac{C(d+nb_s)}{2d\kappa(1+(d-1)/(\ell n^2))}",
    r"for $u=s/(2(1-s))$",
    # Section 10, formulas that are recomputed below
    r"\Delta=n^2+5n-12", r"C=\frac{2d^3}{n^3}",
    r"\kappa_1=\frac{nd}{(n+1)(n+3)}\left(\frac{n+2}{n+1}\right)^{n/2}",
    r"x_1=\frac{2\Delta}{n(n+1)(n+2)}", r"1-w_1=\frac{4d^2}{n\Delta}",
    r"\Gamma_\rho=\frac{2d^4}{n(n^2+2n-4)}", r"\vartheta=1-e_1\left(1-2^{-(n+4)/2}\right)",
    r"\vartheta=1-e_1\left(1-\ell^{p+2}\right)", r"\vartheta_0=\frac{n\ell}{n\ell+1}",
    r"\kappa_1=\frac{nd}{4(n+1)(n+3)\ell^2}\left(1+\frac{s}{\ell(n+1)}\right)^p",
    r"\Lambda_1=\frac{3\Gamma_\sigma}{(2\vartheta+1)\kappa_1}",
    r"\Lambda_2=\frac{2(s+1/9)(n\ell+1)(2d\kappa_1-\Gamma_\rho)}{d^2}",
    r"\Lambda_3=\frac{3\Gamma_\rho}{2d\kappa_1}",
    r"\Gamma_\sigma=\frac{C}{(1-w_1)(1+x_1)^{\nu+1}+w_1(1+x_1)}",
    r"\Gamma_\rho=\frac{Cd}{1+(d-1)/(\ell n^2)}",
    r"x_1=\EE z^2/(\eta\,\EE z)$ and $w_1=(\EE z)^2/\EE z^2",
    r"\frac C{\kappa_1}=\frac{2d^2(n+1)(n+3)}{n^4}\,\frac\ell s\left(1+\frac s{\ell(n+1)}\right)^{-p}",
    r"2e_1(p+2)=\frac{n^2+15n-20}{(n-1)(n+5)}\le\frac{56}{27},",
    r"since $56(n-1)(n+5)-27(n^2+15n-20)=(n-4)(29n-65)$",
    r"\le-\frac4{11}+\frac8{n(n+2)}<0",
    r"$\sqrt\ell(1-\sqrt\ell)/2\le(\sqrt2-1)/4<1/9$", r"\sqrt\ell\ge1/\sqrt2>3/5",
    r"\Gamma_\rho=d^4/(2n^3s(\ell+h_0))", r"$h_0=(n-2)/n^2$",
    r"u_n=\Gamma_\rho/(2d)=(n-1)^3/(n(n^2+2n-4))",
    r"(1+x_1)^{(n+1)/2}\le\exp(\Delta/(n(n+2)))\le\exp(1+3/(n+2))",
    r"$x_1\le2(n+5)/n^2$", r"$1-w_1\le4/n$",
    r"\kappa_1<(1+1/(n+1))^{(n+1)/2}<\sqrt e",
    r"2\left(1-\frac1n\right)^3>\sqrt e\left(\frac4n\exp\left(1+\frac3{n+2}\right)+1+\frac{2(n+5)}{n^2}\right)",
)


def check_displays(tight):
    for term in DISPLAYS:
        require(tight.count(term.replace(" ", "")) == 1, ("display in main.tex", term))


def dirichlet(k, powers):
    """Moment of uniform simplex coordinates with k entries, as in Section 6."""
    num = factorial(k - 1)
    for p in powers:
        num *= factorial(p)
    return Q(num, factorial(k - 1 + sum(powers)))


def check_moments():
    for d in range(2, 12):
        n = d + 1
        require(n*dirichlet(n, (2,)) == Q(2, n + 1), "E |lambda|^2")
        eb = d*dirichlet(d, (2,))
        eb2 = d*dirichlet(d, (4,)) + d*(d - 1)*dirichlet(d, (2, 2))
        require(eb == Q(2, n), "E b")
        require(eb2 == Q(4*(d + 5), (d + 1)*(d + 2)*(d + 3)), "E b^2")
        require(eb - Q(1, d) == Q(d - 1, d*n), "E z")
        require((d*eb - 1)/(d - 1) == Q(1, n), "E alpha")


def check_e():
    partial = sum(Q(1, factorial(k)) for k in range(10))
    tail = Q(1, factorial(10))*Q(11, 10)
    require(partial + tail - 2 < Q(3, 4), "e - 2 < 3/4")


def section8(tight):
    s = Q(5, 12)
    require((1 - 2*s)/2 == Q(1, 12), "1/12")
    require((1 - s)/s == Q(7, 5), "7/5")
    u = Q(5, 14)
    require(u == s/(2*(1 - s)), "5/14")
    polynomial = 1 + u + Q(3, 4)*u*u
    require(polynomial == Q(1139, 784) < Q(28, 19), "28/19")
    require(2*Q(7, 5)/Q(28, 19) == Q(19, 10), "19/10")
    check_threshold()
    for index, printed in enumerate(PRINTED):
        degree = (6, 4)[index]
        require(len(printed) == degree + 1, "degree")
        data = [cleared_differences(j + 2)[index] for j in range(len(printed) + 2)]
        coeff = coefficients(data)
        require(tuple(reversed(coeff)) == (0, 0) + printed, ("coefficients", index))
        require(min(printed) > 0, "sign")
        line = "&" + tex_polynomial(printed) + ("," if index == 0 else ".")
        require(tight.count(line) == 1, f"degree {degree} display in main.tex")


# --------------------------------------------------- Section 10: moments

def poly_mul(a, b):
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            e = tuple(x + y for x, y in zip(ea, eb))
            out[e] = out.get(e, 0) + ca*cb
    return {e: c for e, c in out.items() if c}


def monomial(n, *idx):
    e = [0]*n
    for i in idx:
        e[i] += 1
    return tuple(e)


def quadratic(n, U, rows=None, cols=None):
    rows = range(n) if rows is None else rows
    cols = range(n) if cols is None else cols
    out = {}
    for i in rows:
        for j in cols:
            if U[i][j]:
                e = monomial(n, i, j)
                out[e] = out.get(e, 0) + U[i][j]
    return out


def random_u(n, rng):
    """symmetric integer matrix, zero diagonal, zero total sum, generic row sums"""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    vals = [rng.randint(-5, 5) for _ in pairs[:-1]]
    vals.append(-sum(vals))
    U = [[0]*n for _ in range(n)]
    for (i, j), v in zip(pairs, vals):
        U[i][j] = U[j][i] = v
    return U


def invariants(U):
    n = len(U)
    F = sum(U[i][j]**2 for i in range(n) for j in range(n))
    R = sum(sum(row)**2 for row in U)
    return F, R


def dirichlet_mean(n, poly):
    total = Q(0)
    for e, c in poly.items():
        total += c*dirichlet(n, e)
    return total


def exp_mean(poly):
    total = 0
    for e, c in poly.items():
        m = c
        for k in e:
            m *= factorial(k)
        total += m
    return total


def section10_moments(flat):
    a6, b6 = map(int, unique(flat, r"\+2\\\|U\\\|_F\^2\)\+(\d+)\\\|U\\\|_F\^2\+(\d+)\|U\\one\|\^2\} \{n\(n\+1\)\\cdots\(n\+5\)\}"))
    k1, k2, k3 = map(int, unique(flat, r"\\EE\[Q\^2Y_k\^2\]=(\d+)\\EE Q\^2\+(\d+)\\EE\[Q_kt_k\]\+(\d+)\\EE t_k\^2"))
    m = re.findall(r"\\sum_k\\EE\[Q_kt_k\]=-(\d+)\\\|U\\\|_F\^2", flat)
    require(len(m) == 1, "sum of E Q_k t_k in main.tex")
    qk = -int(m[0])
    e1n = tuple(map(int, unique(flat, r"e_1=\\frac\{n\^2\+(\d+)n-(\d+)\}\{d\(n\+4\)\(n\+5\)\}")))
    e2n = tuple(map(int, unique(flat, r"e_2=\\frac\{n\^2\+(\d+)n-(\d+)\}\{d\(n\+4\)\(n\+5\)\}")))
    w = tuple(map(int, unique(flat, r"\\EE\[X\^2\(nc_2-1\)\]=\\frac\{(\d+)\(n\^2\+(\d+)n-(\d+)\)\\\|U\\\|_F\^2\+(\d+)\(n\^2\+(\d+)n-(\d+)\)\|U\\one\|\^2\}")))
    rng = random.Random(20261222)
    for n in range(4, 8):
        for _ in range(3):
            U = random_u(n, rng)
            F, R = invariants(U)
            X = quadratic(n, U)
            X2 = poly_mul(X, X)
            c2 = {monomial(n, i, i): 1 for i in range(n)}
            rising4 = Q(factorial(n + 3), factorial(n - 1))
            rising6 = Q(factorial(n + 5), factorial(n - 1))
            require(dirichlet_mean(n, X2)*rising4 == 4*R + 2*F, "E X^2, (16)")
            require(dirichlet_mean(n, poly_mul(X2, c2))*rising6 == 2*n*(4*R + 2*F) + a6*F + b6*R, "E X^2 c_2, (27)")
            # the exponential identities behind (27)
            EQ2 = exp_mean(X2)
            require(EQ2 == 4*R + 2*F, "E Q^2")
            st2 = sqk = 0
            for k in range(n):
                others = [i for i in range(n) if i != k]
                Qk = quadratic(n, U, others, others)
                tk = {monomial(n, j): U[k][j] for j in others if U[k][j]}
                lhs = exp_mean(poly_mul(X2, {monomial(n, k, k): 1}))
                eqt = exp_mean(poly_mul(Qk, tk))
                et2 = exp_mean(poly_mul(tk, tk))
                require(lhs == k1*EQ2 + k2*eqt + k3*et2, "E Q^2 Y_k^2")
                st2 += et2
                sqk += eqt
            require(st2 == F + R and sqk == qk*F, "sums over k")
    for n in range(4, 61):
        d = n - 1
        # n E[X^2 c_2] - E[X^2], numerators over n(n+1)...(n+5), F part and R part
        fpart = n*(4*n + a6) - 2*(n + 4)*(n + 5)
        rpart = n*(8*n + b6) - 4*(n + 4)*(n + 5)
        require(fpart == w[0]*(n*n + w[1]*n - w[2]) and rpart == w[3]*(n*n + w[4]*n - w[5]), "E X^2(nc_2-1)")
        e1 = Q(fpart, 2*d*(n + 4)*(n + 5))
        e2 = Q(rpart, 4*d*(n + 4)*(n + 5))
        require(e1 == Q(n*n + e1n[0]*n - e1n[1], d*(n + 4)*(n + 5)), "e_1")
        require(e2 == Q(n*n + e2n[0]*n - e2n[1], d*(n + 4)*(n + 5)), "e_2")
        require(0 < e2 < e1 < 1, "weights in (0,1)")
    return e1n


# --------------------------------------- Section 10: the scalar inequalities

D = 2**96


def sqrt_bounds(y):
    j = isqrt(y.numerator*D*D // y.denominator)
    lo, hi = Q(j, D), Q(j + 1, D)
    require(lo*lo <= y < hi*hi, "square root bracket")
    return lo, hi


def half_power(x, k):
    """bounds for x^(k/2), x > 0 rational, k >= 0"""
    v = x**(k // 2)
    if k % 2 == 0:
        return v, v
    lo, hi = sqrt_bounds(x)
    return v*lo, v*hi


def scalars(n, s, theta_one=False):
    """lower and upper bounds for Lambda_1, Lambda_2, Lambda_3 from the definitions in Section 10"""
    d = n - 1
    ell = 1 - s
    eta = ell*n/d
    nu = Q(d, 2)
    a = 1 - n*s/d
    ez = Q(d - 1, d*n)
    ez2 = Q(4*(d + 5), n*(n + 1)*(n + 2)) - Q(4, n*d) + Q(1, d*d)
    x1 = ez2/(eta*ez)
    w1 = ez*ez/ez2
    require(0 < w1 <= 1, "w_1")
    C = nu/((1 - a)*eta*n)
    require(C == Q(d**3, 2*n**3)/(s*ell), "C")
    plo, phi = half_power(1 + x1, n + 1)
    gs_lo = C/((1 - w1)*phi + w1*(1 + x1))
    gs_hi = C/((1 - w1)*plo + w1*(1 + x1))
    gr = C*d/(1 + (d - 1)/(ell*n*n))
    klo, khi = half_power(1 + s/(ell*(n + 1)), n)
    base = Q(n*d, 4*(n + 1)*(n + 3))/ell**2
    k_lo, k_hi = base*klo, base*khi
    e1 = Q(n*n + 15*n - 20, d*(n + 4)*(n + 5))
    llo, lhi = half_power(ell, n + 4)
    th_lo, th_hi = (Q(1), Q(1)) if theta_one else (1 - e1*(1 - llo), 1 - e1*(1 - lhi))
    l1 = (3*gs_lo/((2*th_hi + 1)*k_hi), 3*gs_hi/((2*th_lo + 1)*k_lo))
    f2 = 2*(s + Q(1, 9))*(n*ell + 1)/d**2
    l2 = (f2*(2*d*k_lo - gr), f2*(2*d*k_hi - gr))
    l3 = (3*gr/(2*d*k_hi), 3*gr/(2*d*k_lo))
    return l1, l2, l3, dict(C=C, x1=x1, w1=w1, gr=gr, k=(k_lo, k_hi), th=(th_lo, th_hi), e1=e1)


def e_bounds():
    """e from the series with a geometric tail"""
    lo = sum(Q(1, factorial(k)) for k in range(25))
    return lo, lo + Q(2, factorial(25))


def exp_bounds(x):
    """exp(x) for 0 <= x <= 1/2"""
    lo = sum(x**k/factorial(k) for k in range(30))
    return lo, lo + 2*x**30/factorial(30)


def section10_scalars(flat):
    half = Q(1, 2)
    top = int(unique(flat, r"For \$4\\le n\\le(\d+)\$ an exact computation"))
    table = {n: scalars(n, half) for n in range(4, top + 1)}
    for n, (l1, l2, l3, q) in table.items():
        d = n - 1
        require(l1[0] > 1 and l2[1] < 1 and l3[0] > 1, ("scalar inequalities", n))
        delta = n*n + 5*n - 12
        require(q["C"] == Q(2*d**3, n**3) and q["x1"] == Q(2*delta, n*(n + 1)*(n + 2)), "closed forms C, x_1")
        require(1 - q["w1"] == Q(4*d*d, n*delta) and q["gr"] == Q(2*d**4, n*(n*n + 2*n - 4)), "closed forms w_1, Gamma_rho")
        require(1 + half/(half*(n + 1)) == Q(n + 2, n + 1), "base of kappa_1")
        require(delta > d*d and 1 - q["w1"] <= Q(4, n) and q["x1"] <= Q(2*(n + 5), n*n), "tail estimates")
    n1 = min(table, key=lambda n: table[n][0][0])
    n2 = max(table, key=lambda n: table[n][1][1])
    n3 = min(table, key=lambda n: table[n][2][0])
    i1, f1, m1 = unique(flat, r"The least value of \$\\Lambda_1\$ is \$(\d)\.(\d+)\\ldots\$, at \$n=(\d+)\$")
    i2, f2, i3, f3, m23 = unique(flat, r"The largest value of \$\\Lambda_2\$ is \$(\d)\.(\d+)\\ldots\$ and the least value of \$\\Lambda_3\$ is \$(\d)\.(\d+)\\ldots\$, both at \$n=(\d+)\$")
    require(n1 == int(m1) and n2 == int(m23) and n3 == int(m23), "positions of the extremes")
    require(truncation_ok(*table[n1][0], i1, f1), "least Lambda_1")
    require(truncation_ok(*table[n2][1], i2, f2), "largest Lambda_2")
    require(truncation_ok(*table[n3][2], i3, f3), "least Lambda_3")
    # the elementary tail for n >= top
    elo, ehi = e_bounds()
    se_lo, _ = sqrt_bounds(elo)
    _, se_hi = sqrt_bounds(ehi)
    n = top
    x3lo, x3hi = exp_bounds(Q(3, n + 2))
    left = 2*(1 - Q(1, n))**3
    right_hi = se_hi*(Q(4, n)*ehi*x3hi + 1 + Q(2*(n + 5), n*n))
    right_lo = se_lo*(Q(4, n)*elo*x3lo + 1 + Q(2*(n + 5), n*n))
    i4, f4, i5, f5 = unique(flat, r"at \$n=200\$ they are \$(\d)\.(\d+)\\ldots\$ and \$(\d)\.(\d+)\\ldots\$")
    require(left > right_hi, "tail inequality for Lambda_1")
    require(truncation_ok(left, left, i4, f4) and truncation_ok(right_lo, right_hi, i5, f5), "tail values")
    p, qq = map(int, unique(flat, r"\\frac\{11\}9\\,\\frac\{(\d+)\}\{(\d+)\}\\left"))
    require((p, qq) == (n + 2, n - 1), "tail factor")
    u = Q((n - 1)**3, n*(n*n + 2*n - 4))
    require(u == (1 - Q(1, n))**3/(1 + Q(2, n) - Q(4, n*n)), "u_n")
    j6, g6 = unique(flat, r"\\left\(\\sqrt e-u_\{200\}\\right\)<(\d)\.(\d+),")
    j7, g7 = unique(flat, r"\\frac\{3u_\{200\}\}\{\\sqrt e\}>(\d)\.(\d+) \.")
    require(Q(11, 9)*Q(p, qq)*(se_hi - u) < decimal(j6, g6) < 1, "tail bound for Lambda_2")
    require(3*u/se_hi > decimal(j7, g7) > 1, "tail bound for Lambda_3")
    # u_n increases: 1 + 2/n - 4/n^2 decreases for n >= 4
    for n in range(4, 400):
        require(Q((n)**3, (n + 1)*((n + 1)**2 + 2*(n + 1) - 4)) > Q((n - 1)**3, n*(n*n + 2*n - 4)), "u_n increases")
    # the monotonicity in s
    for n in range(4, 300):
        require(56*(n - 1)*(n + 5) - 27*(n*n + 15*n - 20) == (n - 4)*(29*n - 65), "56/27 identity")
        require(Q(n*n + 15*n - 20, (n - 1)*(n + 5)) <= Q(56, 27), "2 e_1 (p+2)")
        require(2*Q(n*n + 15*n - 20, (n - 1)*(n + 4)*(n + 5))*Q(n + 4, 2) == Q(n*n + 15*n - 20, (n - 1)*(n + 5)), "2 e_1 (p+2) formula")
        require(-Q(4, 11) + Q(8, n*(n + 2)) < 0, "log derivative of P_-")
    require(half*(9*half + 1) == Q(11, 4) and -1/(half*(9*half + 1)) == -Q(4, 11), "s(9s+1) at 1/2")
    require(Q(56, 27) < 4, "log derivative of Lambda_1")
    # Lemma 10: sqrt(l) >= 1/sqrt 2 > 3/5 and (sqrt 2 - 1)/4 < 1/9
    require(Q(1, 2) > Q(9, 25), "1/sqrt 2 > 3/5")
    require(Q(13, 9)**2 > 2, "(sqrt 2 - 1)/4 < 1/9")
    # the remarks: theta = 1 at n = 12, and s = 0.504
    i8, f8, n8 = unique(flat, r"one would get \$\\Lambda_1=(\d)\.(\d+)\\ldots\$ at \$n=(\d+)\$ and \$s=1/2\$")
    l1c = scalars(int(n8), half, theta_one=True)[0]
    require(l1c[1] < 1 and truncation_ok(*l1c, i8, f8), "control without the sixth moment")
    i9, f9, lo9, hi9 = unique(flat, r"At \$s=(\d)\.(\d+)\$ the inequality \$\\Lambda_1>1\$ fails for \$(\d+)\\le n\\le(\d+)\$")
    sx = decimal(i9, f9)
    require(sx > half, "s beyond 1/2")
    for n in range(int(lo9), int(hi9) + 1):
        require(scalars(n, sx)[0][1] < 1, ("failure at s", n))
    for n in (int(lo9) - 1, int(hi9) + 1):
        require(scalars(n, sx)[0][0] > 1, ("no failure next to the range", n))
    return table[n1][0], table[n2][1], table[n3][2]


def run():
    raw, text, flat, tight = read_source()
    check_moments()
    check_e()
    section8(tight)
    check_displays(tight)
    section10_moments(flat)
    l1, l2, l3 = section10_scalars(flat)
    # an arbitrary edit of main.tex deliberately invalidates this release
    require(sha256(raw).hexdigest() == SOURCE_SHA256, "main.tex differs from the distributed text")
    print("Degree 6, descending coefficients", *PRINTED[0])
    print("Degree 4, descending coefficients", *PRINTED[1])
    print("Limiting coefficient crosses one between 0.4257 and 0.4258")
    print("Section 10: n = 4..200 at s = 1/2, least Lambda_1 > %.7f, largest Lambda_2 < %.7f, least Lambda_3 > %.7f"
          % (float(l1[0]) - 5e-8, float(l2[1]) + 5e-8, float(l3[0]) - 5e-8))
    print("PASS -", COUNT, "exact assertions and source agreement")


if __name__ == "__main__":
    try:
        run()
    except (ArithmeticError, ValueError, OSError, IndexError) as exc:
        print("FAIL -", exc, file=sys.stderr)
        sys.exit(1)
