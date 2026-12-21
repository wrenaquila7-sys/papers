"""Reproduce the bounds in the fixed-volume examples using rational arithmetic."""

from fractions import Fraction as Q
from math import comb
from pathlib import Path


def require(truth, reason):
    if not truth:
        raise ArithmeticError(reason)


def compact(s):
    return "".join(s.split())


def printed(*formulas):
    text = (Path(__file__).resolve().parents[1] / "main.tex").read_text("ascii")
    section = text.split(r"\section{What changes at fixed volume}")[1]
    source = compact(section.split(r"\begin{thebibliography}")[0])
    for formula in formulas:
        require(compact(formula) in source, "Expected formula in main.tex: " + formula)


def integral(n):
    # Integral from 0 to 1 of (1-u^2)^n, by the binomial theorem.
    return sum(Q((-1)**i * comb(n, i), 2*i + 1) for i in range(n + 1))


def atan_interval(q):
    # Consecutive lower and upper partial sums for arctan(1/q).
    term = lambda i: Q((-1)**i, (2*i + 1)*q**(2*i + 1))
    low = sum(term(i) for i in range(4))
    return low, low + term(4)


pi_lo, pi_hi = Q(314, 100), Q(22, 7)


def normalisations():
    # Machin's identity.
    l, h = atan_interval(5)
    m, n = atan_interval(239)
    require(pi_lo < 16*l - 4*n < 16*h - 4*m < pi_hi, "pi interval")
    # k[d] is kappa_d with the factor pi^floor(d/2) removed.
    k = [Q(1), Q(2)]
    for d in range(2, 7):
        k.append(2*k[d-2]/d)
    require(2*k[3]/k[4] == Q(16, 3), "four-dimensional slab")
    require(2*k[5]/k[6] == Q(32, 5), "six-dimensional slab")
    for d, j, factor in [(4, 2, 4), (6, 2, 6), (6, 4, 12)]:
        require(j*k[j]*k[d-j]/k[d] == factor, "radial slicing factor")


def four():
    printed(r"b=1/\sqrt2", r"4\int_b^1 z(z-b)^2\dd z",
            r"\frac{(1-b)^3(3+b)}3=\frac{23}{12}-\frac{4\sqrt2}{3}<\frac1{32}",
            r"a=11/14", r"3/5<c<5/8",
            r"\frac{16}{3\pi}\int_a^1(1-x^2)^{3/2}\dd x",
            r"\frac{16}{3\pi}\int_0^a(\sqrt{1-x^2}-c)^3\dd x",
            r"\frac{16}{3\pi}\frac25(1-a)c^3>\frac1{32}",
            r"\frac{16}{3\pi}a(1-c)^3\frac{16}{35}>\frac1{32}", r"\pi<22/7")
    # Expand 4 integral_b^1 z (z-b)^2 dz in the basis 1, sqrt(2).
    b2 = Q(1, 2)
    constant = 1 + 2*b2 - b2**2/3
    coeff = Q(8, 3)/2
    require((constant, coeff) == (Q(23, 12), Q(4, 3)), "self-dual volume")
    bound = Q(1, 32)
    require(0 < (constant - bound)**2 < 2*coeff**2, "self-dual bound")
    a = Q(11, 14)
    low, high = Q(3, 5), Q(5, 8)
    require(low**2 < 1 - a*a < high**2, "transverse parameter")
    require(integral(3) == Q(16, 35), "cubic integral")
    lens = 16/(3*pi_hi) * Q(2, 5)*(1-a)*low**3
    spindle = 16/(3*pi_hi) * a*(1-high)**3*integral(3)
    require(min(lens, spindle) > bound, "dimension four separation")
    print("d = 4   self-dual volume <", bound, "< min of", lens, "and", spindle)


def six():
    printed(r"below $1.086\cdot10^{-20}$", r"a=14/1000", r"s=216/10000",
            r"6\int_0^a x(\sqrt{1-x^2}-b)^4",
            r"\frac{3a^{10}}{80(1-a^2)^2}<1.086\cdot10^{-20}",
            r"\frac{s^{11}}{5\pi}\int_0^1(1-u^2)^5\dd u>1.122\cdot10^{-20}",
            r"12\int_0^b x^3(\sqrt{1-x^2}-a)^2",
            r"1-\frac{16}5a+3a^2=0.955788", r"1-\frac{32s}{5\pi}>0.95597",
            r"3.14<\pi<22/7", r"\int_0^1(1-u^2)^5\dd u=\prod_{i=1}^5 2i/(2i+1)")
    a, s = Q(14, 1000), Q(216, 10000)
    # Integral of x (a^2-x^2)^4 is a^10/10 over [0,a].
    require(Q(6, 10*2**4) == Q(3, 80), "two-lens coefficient")
    upper = 3*a**10/(80*(1-a*a)**2)
    product = Q(1)
    for i in range(1, 6):
        product *= Q(2*i, 2*i+1)
    require(integral(5) == product, "quintic integral")
    lower = Q(32, 5*2**5)*s**11*integral(5)/pi_hi
    require(upper < Q("1.086e-20") < Q("1.122e-20") < lower, "volume bounds")
    # Integral of x^3 sqrt(1-x^2) over [0,1] is 1/3 - 1/5.
    dual = 12*(Q(1, 4) - Q(1, 6) - 2*a*(Q(1, 3)-Q(1, 5)) + a*a/4)
    lens = 1 - 32*s/(5*pi_lo)
    require(dual == 1 - Q(16, 5)*a + 3*a*a == Q("0.955788"), "dual integral")
    require(dual < Q("0.95597") < lens, "dual bounds")
    print("d = 6   two-lens volume < 1.086e-20 < 1.122e-20 < spindle volume")
    print("        dual volume < 0.955788 < 0.95597 < lens volume")


if __name__ == "__main__":
    normalisations()
    four()
    six()
