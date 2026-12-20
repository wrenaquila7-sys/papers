"""Reproduce the moments and comparisons in Sections 6 through 8.1.

Run with python3 -I -B anc/replay.py. All operations are exact.
The key factors and coefficients must also agree with main.tex.
"""

from fractions import Fraction as Q
from math import factorial
from pathlib import Path

# Coefficients printed in Section 8, in descending powers of d - 2.
PRINTED = (
    (171, 1484, 2713, 22826, 196776, 509380, 400830),
    (49, 1299, 8288, 16356, 10368),
)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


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
    # Independently derive the three factors from the moments in Section 7.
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
        # Add the kth forward difference times binom(j,k).
        for i, c in enumerate(falling):
            result[i] += c*values[0]/factorial(k)
        values = [b - a for a, b in zip(values, values[1:])]
        # Multiply the falling factorial by j - k.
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
            require(s == Q(4257, 10000) and factor > upper,
                    "lower endpoint of crossing")
        else:
            require(s == Q(4258, 10000) and factor < lower,
                    "upper endpoint of crossing")


def tex_polynomial(coeff):
    """Render the positive integer coefficients in descending powers of j."""
    powers = range(len(coeff) - 1, -1, -1)
    return "+".join(str(c) + (f"j^{i}" if i > 1 else "j" if i else "")
                    for c, i in zip(coeff, powers))


def check_displays(tex):
    """Compare key factors in the source, ignoring white space."""
    for term in (
            r"\frac{d^2+7d-6}{2\ell n(d+3)}",
            r"\frac{d(d-1)}{2\ell n^2}",
            r"F=\frac{d^2(d+2)(d+4)}{n^4}",
            r"2\frac\ell s\,e^{-s/(2\ell)}F>\frac{19}{10}F",
            r"\ell/s\ge7/5",
            r"s/(2\ell)\le5/14",
            r"e^u\le1+u+3u^2/4",
            r"$28/19$",
            r"x-y=\frac{3d^2+2d-3}{\ell n^2(d+3)}",
            r"1-X_0=\frac{(d-7)^2+8}{7n(d+3)}",
            r"\frac{19}{10}F&>1+X_0-Y_0+\frac34X_0^2",
            r"\frac{19}{20}F\left(1+\frac{n}{12d}\right)&>1+\frac{12(d-1)}{7n^2}",
            r"$490n^4(d+3)^2$",
            r"$1680n^4$",
            r"$0.4257$ and $0.4258$",
            r"include$s=5/12$",
            r"replaced by $7/12$",
            r"values at $7/12$",
            r"since $e-2<3/4$",
            r"At $u=5/14$",
            r"\kappa=\frac{nd}{4(n+1)(n+3)\ell^2}\exp\left(\frac{s}{2\ell}\right)",
            r"\frac{B(G)}{B_*}\le 1+\kappa(\sigma^2+2d\rho^2)",
            r"\frac{p(p+1)}2\ell^{-p-2}X^2",
            r"\EE X^2=\frac{4|U\one|^2+2\|U\|_F^2}{n(n+1)(n+2)(n+3)}",
            r"\EE\prod_{j=1}^n\lambda_j^{k_j}=\frac{(n-1)!\prod_j k_j!}{(n-1+k)!}",
            r"\EE|\lambda|^2=2/(n+1)",
            r"b=\sum_{j=1}^d\beta_j^2,\quad z=b-\frac1d",
            r"\alpha=\frac{db-1}{d-1},\quad \eta=a+\frac1d=\frac{\ell n}{d}",
            r"\overline{(R_i-M)^2}=\alpha\sigma^2+(1-\alpha)\rho^2",
            r"&\ge\alpha\sigma^2+(1-\alpha+1/12)\rho^2",
            r"\frac{\alpha\sigma^2+(1-\alpha+1/12)\rho^2}{1+z/\eta}",
            r"x&=\frac{(\nu+1)\EE z^2}{\eta\,\EE z}",
            r"\EE b=\frac2n",
            r"\EE b^2=\frac{4(d+5)}{(d+1)(d+2)(d+3)}",
            r"\EE z=\frac{d-1}{dn}",
            r"\EE\alpha=\frac1n",
            r"C&=\frac{\nu}{(1-a)\eta n}",
            r"\frac{C}{e^x-y}\sigma^2",
            r"\frac{C(d+n/12)}{1+(d-1)/(\ell n^2)}\rho^2",
            r"=\frac{d+n/12}{n(1+(d-1)/(\ell n^2))}",
            r"$(1-2s)\rho^2/2\ge\rho^2/12$",
            r"$b_s=(1-2s)/2$",
            r"=\frac{1-s}{s}(1+b_s)\exp\left(-\frac{s}{2(1-s)}\right)",
            r"its sum through degree five",
            r"$u^6/(6!(1-u/7))$",
            r"$s=0.4258$",
            r"Since $\ell\ge7/12$, both $x$ and $x-y$",
            r"\frac34X_0^2\ \ge e^x-y,",
            r"\frac{12(d-1)}{7n^2}\ \ge 1+\frac{d-1}{\ell n^2}.",
            r"in $j=d-2$",
            r"The choice $5/12$",
            r"For $0<s<1/2$ keep",
            r"in place of $1/12$",
            r"\lim_{d\to\infty}\frac{C(d+nb_s)}{2d\kappa(1+(d-1)/(\ell n^2))}",
            r"for $u=s/(2(1-s))$"):
        require(tex.count(term.replace(" ", "")) == 1, ("factor in main.tex", term))


def dirichlet(k, powers):
    """Moment of uniform simplex coordinates with k entries, as in Section 6."""
    num = factorial(k - 1)
    for p in powers:
        num *= factorial(p)
    return Q(num, factorial(k - 1 + sum(powers)))


def check_moments():
    """Recompute the moments of Section 7 from the Section 6 formula."""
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
    """e - 2 < 3/4, by the series with a geometric tail."""
    partial = sum(Q(1, factorial(k)) for k in range(10))
    tail = Q(1, factorial(10))*Q(11, 10)
    require(partial + tail - 2 < Q(3, 4), "e - 2 < 3/4")


def main():
    check_moments()
    check_e()
    # The exponential bound at u = 5/14 and the factor 19/10.
    s = Q(5, 12)
    require((1 - 2*s)/2 == Q(1, 12), "1/12")
    require((1 - s)/s == Q(7, 5), "7/5")
    u = Q(5, 14)
    require(u == s/(2*(1 - s)), "5/14")
    polynomial = 1 + u + Q(3, 4)*u*u
    bound = Q(28, 19)
    require(polynomial == Q(1139, 784) < bound, "28/19")
    require(2*Q(7, 5)/bound == Q(19, 10), "19/10")
    check_threshold()
    source = Path(__file__).resolve().parents[1] / "main.tex"
    tex = "".join(source.read_text(encoding="ascii").split())
    check_displays(tex)
    require(len(PRINTED) == 2, "number of polynomials")
    for index, printed in enumerate(PRINTED):
        # Clearing the displayed denominators gives degrees at most 6 and 4.
        # Take two extra values and require the two higher coefficients to vanish.
        degree = (6, 4)[index]
        require(len(printed) == degree + 1, "degree")
        data = [cleared_differences(j + 2)[index]
                for j in range(len(printed) + 2)]
        coeff = coefficients(data)
        require(tuple(reversed(coeff)) == (0, 0) + printed,
                ("coefficients", index, coeff))
        require(min(printed) > 0, "sign")
        line = "&" + tex_polynomial(printed) + ("," if index == 0 else ".")
        require(tex.count(line) == 1, f"degree {degree} display in main.tex")
        print(f"Degree {degree}, descending coefficients", *printed)
    print("Limiting coefficient crosses one between 0.4257 and 0.4258")


if __name__ == "__main__":
    main()
