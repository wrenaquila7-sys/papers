#!/usr/bin/env python3
"""Checks for the paper "The ball-to-shell transition for the Robin Laplacian with negative
boundary parameter in high dimension" (W. Aquila, December 2026).

Part 1 (EXACT) verifies, with SymPy and exact rational arithmetic, the algebraic identities and
the numerical margins used in the paper. Part 2 (FLOAT) evaluates b_n, p_n and d_n, finds the
first dimensions in a finite scan satisfying the model comparisons, and computes
the coupling at which the shell of inner radius p_n ties with the ball (Table 1). No proof in the
paper depends on Part 2, and floating-point output certifies no asymptotic statement.

Requires Python 3.10 or later with SymPy and mpmath. Run:  python3 check.py
"""
import math
from fractions import Fraction as Q

import mpmath as mp
import sympy as sy


def same(x, y):
    """Assert that two SymPy expressions agree identically."""
    assert sy.simplify(sy.together(x - y)) == 0, (x, y)


def part1():
    r, n, bt, K, q, w, p, h = sy.symbols("r n beta K q w p h", positive=True)
    m = n - 1
    qprime = K - q**2 - m * q / r          # Riccati equation (2.1), K = k^2
    kappa = K / bt - bt - m                # kappa = q'(1) / beta

    def ddr(v):
        """Derivative in r of an expression in (r, q, w), using w' = 2 q w and the Riccati equation."""
        return sy.diff(v, r) + 2 * q * w * sy.diff(v, w) + qprime * sy.diff(v, q)

    # Identity (2.4): (r^m w q)' = r^m w (k^2 + q^2).
    same(sy.expand(ddr(r**m * w * q) / r**m), sy.expand(w * (K + q**2)))
    # Section 5: the radial density D_0, equation (5.8).
    g = w * (K + q**2) / bt
    D0 = ddr(w) + m / r * w - g
    same(D0, w * (m * (1 / r - 1) - kappa - (q - bt) ** 2 / bt))
    # Section 7: D_- = J + (r/n) J' and the ratio D_-/J, equation (7.1).
    Dminus = w * (m / r + 2 * q + (K + q**2) / bt)
    J = n / r * (1 + q / bt) * w
    same(Dminus, J + r / n * ddr(J))
    same(Dminus / J, 1 + (2 * r * q + r * qprime / (bt + q) - 1) / n)
    # Section 7: the Newtonian term divided by J.
    same(w * (bt + q) ** 2 / bt / J, r * (bt + q) / n)
    print("EXACT  Riccati identities: flux identity, D_0, D_- = J + (r/n) J', Newtonian term over J")

    # First-order model in h = 1/n: Lemma 5 and the expansions (7.3), (7.4), (7.6), (7.7).
    qapp = r * (bt + h * bt**2 * (1 - r**2))
    logw = bt * (r**2 - 1) - h * bt**2 * (1 - r**2) ** 2 / 2
    same(sy.diff(logw, r), 2 * qapp)
    kapp = sy.diff(qapp, r).subs(r, 1) / bt
    same(kapp, 1 - 2 * h * bt)
    same(sy.diff(qapp, r), bt + h * bt**2 * (1 - 3 * r**2))
    coeff = sy.diff(logw + sy.log(1 + qapp / bt) - sy.log(kapp), h).subs(h, 0)
    same(coeff, -(bt**2) * (1 - r**2) ** 2 / 2 + 2 * bt + bt * r * (1 - r))
    F = sy.log(n) + sy.log(1 + 1 / r) - bt * (1 - r**2)
    rF = r * sy.diff(F, r)
    same(rF, 2 * bt * r**2 - 1 / (1 + r))
    same(rF.subs(bt, 1 / (2 * r**2 * (1 + r))), 0)
    same(sy.diff(F, r, 2) - 2 * bt, (1 + 2 * r) / (r**2 * (1 + r) ** 2))
    bracket = (2 * r * qapp + r * sy.diff(qapp, r) / (bt + qapp) - 1).subs(h, 0)
    same(bracket, rF)
    newton = (r * (bt + qapp)).subs(h, 0)
    A = -(bt**2) * (1 - r**2) ** 2 / 2 + 2 * bt * (1 + r)
    same(coeff + newton, A)
    same(A.subs(r, p) / (1 - p**2), -(bt**2) * (1 - p**2) / 2 + 2 * bt / (1 - p))
    # The model f_beta of Theorem 2 in the variable x = log r.
    f = F + A / n
    f1 = r * sy.diff(f, r)
    same(f1, 2 * bt * r**2 - 1 / (1 + r) + (2 * bt**2 * r**2 * (1 - r**2) + 2 * bt * r) / n)
    same(r * sy.diff(f1, r), 4 * bt * r**2 + r / (1 + r) ** 2 + (4 * bt**2 * r**2 * (1 - 2 * r**2) + 2 * bt * r) / n)
    print("EXACT  first-order expansions, the model f_beta and its derivatives, the value d_n")

    # Remark 16: second-order coefficient of log w and the constant 5/6.
    t = sy.symbols("t", positive=True)
    same(sy.integrate(t ** (n + 1) * (1 - r**2 * t**2), (t, 0, 1)), 1 / (n + 2) - r**2 / (n + 4))
    c3 = 4 * sy.integrate(t**3 - t**5, (t, r, 1))
    same(c3, sy.Rational(1, 3) - r**4 + 2 * r**6 / 3)
    Kn = (1 - p**2) ** 2 / 2 + (sy.Rational(1, 3) - p**4 + 2 * p**6 / 3) / (1 - p**2)
    assert Kn.subs(p, 0) == sy.Rational(5, 6)
    same(sy.diff(A, bt), -bt * (1 - r**2) ** 2 + 2 * (1 + r))
    print("EXACT  second-order weight coefficient 1/3 - r^4 + 2 r^6/3 and the limit 5/6")

    # Lemma 13 and (9.8): the two endpoint eliminations for a x^2 - c y^2 + G (x - y)^2 / T.
    a, c, T, x, y, G = sy.symbols("a c T x y G", positive=True)
    P = a * x**2 - c * y**2 + G * (x - y) ** 2 / T
    same(P.subs(x, sy.solve(sy.diff(P, x), x)[0]).subs(G, 1), y**2 * (a / (1 + a * T) - c))
    same(P.subs(y, sy.solve(sy.diff(P, y), y)[0]), x**2 * (a - c / (1 - c * T / G)))
    # Section 9.2: the logarithmic integral.
    prim = r**n / n * (sy.log(r / p) - 1 / n)
    same(sy.diff(prim, r), r ** (n - 1) * sy.log(r / p))
    same(prim.subs(r, p), -(p**n) / n**2)
    # Section 4: the cap inequality (4.6) and the heat-kernel integral of Lemma 8.
    th, mm = sy.symbols("theta m", positive=True)
    same(sy.diff(sy.tan(th) * sy.sin(th) ** (mm - 1), th) - mm * sy.sin(th) ** (mm - 1),
         sy.sin(th) ** (mm + 1) / sy.cos(th) ** 2)
    xx = sy.symbols("x", positive=True)
    same(sy.diff(sy.atan(sy.sqrt(sy.exp(2 * xx) - 1)), xx), 1 / sy.sqrt(sy.exp(2 * xx) - 1))
    print("EXACT  endpoint eliminations, logarithmic integral, cap inequality, heat-kernel integral")

    # Lemma 9: margins of the pointwise inequality (5.4) and of the collar. Here pi < 22/7.
    psi_max = Q(3, 2) * Q(22, 7) / 20
    vmin = Q(97, 100)
    zmax, cmax = Q(1, 10), Q(1, 20)
    assert 1 - psi_max**2 / 2 >= vmin
    assert 1 + vmin - 2 * cmax >= Q(187, 100) and Q(187, 100) / 2 > Q(9, 10)
    assert Q(13, 20) * (2 * vmin - Q(13, 20) * zmax**2 - 2 * cmax) > Q(118, 100)
    assert (1 + Q(20, 3)) / 36 < Q(22, 100)
    assert Q(118, 100) - Q(115, 100) > 0 and Q(9, 10) - Q(22, 100) > 0
    # Collar: the density r^m lies in [0.98, 1.02] since (1 - 1/(100 n))^n >= 1 - 1/100 and e^(1/100) < 1.02.
    assert 1 - Q(1, 100) > Q(98, 100)
    assert sum(Q(1, 100) ** j / math.factorial(j) for j in range(6)) + Q(1, 10**10) < Q(102, 100)
    assert Q(1, 2) / Q(98, 100) < Q(52, 100)
    assert Q(65, 100) * Q(3, 100) < Q(3, 100)
    assert 1 - Q(52, 100) - (Q(65, 100) + Q(3, 100)) / 2 > Q(1, 20)
    assert (Q(1, 20) - Q(1, 100)) * Q(98, 100) > Q(3, 100)
    # Lemma 8: the sup bound (pi/2)(3/100) < 1/20.
    assert Q(22, 7) / 2 * Q(3, 100) < Q(1, 20)
    print("EXACT  margins of the pointwise field inequality and of the collar (coefficient above 1/20)")

    # Section 10.
    sig, R, s, yv = sy.symbols("sigma R s y", positive=True)
    same((1 - sig**2 / r**2) * (r**2 / sig**2 - 1), ((r**2 - sig**2) / (r * sig)) ** 2)
    same(sig / r + (r**2 - sig**2) / (r * sig), r / sig)
    assert Q(1, 10) - Q(2, 2500) > Q(1, 12)
    assert 1 + (Q(11, 10) * Q(101, 100)) ** 2 < Q(23, 10)
    assert Q(1, 1000) - Q(23, 10) / 2500 == Q(8, 100000)
    same(R**2 - s**2 - 2 * s**2 * sy.log(R / s) - (R - s) ** 2, 2 * s**2 * (R / s - 1 - sy.log(R / s)))
    # ((1 - l/2000)/(1 - l/1000))^2 - 1 - l/1000 = (5 a^2/4 - a^3)/(1 - a)^2 >= 0 with a = l/1000 <= 1/1000.
    l = sy.symbols("l", positive=True)
    a1 = l / 1000
    same(((1 - l / 2000) / (1 - l / 1000)) ** 2 - 1 - l / 1000, (5 * a1**2 / 4 - a1**3) / (1 - a1) ** 2)
    # Lemma 14: the forcing terms of the Riccati comparison.
    same(1 / (1 - yv) - 1 / (R - yv), (R - 1) / ((1 - yv) * (R - yv)))
    same(1 / (1 - yv) + 1 / (s + yv), (1 + s) / ((1 - yv) * (s + yv)))
    print("EXACT  Section 10 constants, the angular payment identity, the convexity gap, layer comparison")


def model(n):
    """b_n, p_n, d_n in double precision. p solves log(n(1+1/p)) = (1-p)/(2 p^2)."""
    lo, hi = 1e-9, 1.0 / 3.0
    def g(p):
        return math.log(n) + math.log1p(1.0 / p) - (1.0 - p) / (2.0 * p * p)
    assert g(lo) < 0 < g(hi)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if g(mid) < 0:
            lo = mid
        else:
            hi = mid
    p = 0.5 * (lo + hi)
    b = 1.0 / (2.0 * p * p * (1.0 + p))
    d = b - b * b * (1.0 - p * p) / (2.0 * n) + 2.0 * b / (n * (1.0 - p))
    return b, p, d


def first_dimension(test, lo, hi):
    """Smallest n in [lo, hi] with test(n) true, after checking that test is monotone on the range."""
    values = [test(n) for n in range(lo, hi + 1)]
    first = values.index(True) + lo
    assert not any(values[: first - lo]) and all(values[first - lo:])
    return first


def model_mp(n):
    n = mp.mpf(n)
    b = lambda p: 1 / (2 * p**2 * (1 + p))
    p = mp.findroot(lambda p: mp.log(n * (1 + 1 / p)) - b(p) * (1 - p**2), (mp.mpf("0.1"), mp.mpf("0.3")),
                    solver="illinois", tol=mp.mpf(10) ** (-mp.mp.dps + 8))
    B = b(p)
    return B, p, B - B**2 * (1 - p**2) / (2 * n) + 2 * B / (n * (1 - p))


class Ball:
    """Radial data of the unit ball in dimension n at coupling beta: u is the regular solution of
    u'' + (n-1) u'/r = K u, so u(r) is proportional to 0F1(n/2, K r^2/4), and K solves q(1) = beta."""

    def __init__(self, n, beta):
        self.n, self.beta = n, mp.mpf(beta)
        self.K = mp.findroot(lambda K: self.q(1, K) - self.beta, n * self.beta + self.beta**2)
        assert abs(self.q(1) - self.beta) < mp.mpf(10) ** (-mp.mp.dps + 12)
        self.kappa = (self.K - self.beta**2 - (n - 1) * self.beta) / self.beta

    def u(self, r, K=None, shift=0):
        K = self.K if K is None else K
        return mp.hyp0f1(mp.mpf(self.n) / 2 + shift, K * mp.mpf(r) ** 2 / 4)

    def q(self, r, K=None):
        K = self.K if K is None else K
        return K * r / self.n * self.u(r, K, 1) / self.u(r, K)

    def w(self, r):
        return (self.u(r) / self.u(1)) ** 2


def criterion(n, beta, r, exact_outer):
    """B/A + B T - 1 for the shell of inner radius r. It is negative exactly when the shell has a
    larger first eigenvalue than the ball (Lemma 13). With exact_outer the three quantities are
    evaluated as defined. Otherwise A is replaced by beta kappa r^n / n, a relative change O(r^n),
    and T by the integral truncated at z = (n-2) log(rho/r) = 160. On the table rows
    the relative omitted tail is at most exp(-160), by monotonicity of 1/w."""
    ball = Ball(n, beta)
    r = mp.mpf(r)
    if exact_outer:
        R = (1 + r**n) ** (mp.mpf(1) / n)
        A = R ** (n - 1) * ball.w(R) * (ball.q(R) - ball.beta)
        B = r ** (n - 1) * ball.w(r) * (ball.q(r) + ball.beta)
        if n <= 4:
            T = mp.quad(lambda rho: 1 / (rho ** (n - 1) * ball.w(rho)), mp.linspace(r, R, 9))
        else:
            Z = (n - 2) * mp.log(R / r)
            cuts = [c for c in (0, 2, 8, 30, 80, 160, 400) if c < Z] + [Z]
            T = mp.quad(lambda z: mp.exp(-z) / ball.w(r * mp.exp(z / (n - 2))), cuts) * r ** (2 - n) / (n - 2)
        return B / A + B * T - 1
    J = n / r * (1 + ball.q(r) / ball.beta) * ball.w(r)
    assert (n - 2) * mp.log(1 / r) > 160
    ur = ball.u(r)
    integral = mp.quad(lambda z: mp.exp(-z) * (ur / ball.u(r * mp.exp(z / (n - 2)))) ** 2, [0, 2, 8, 30, 80, 160])
    BT = (ball.q(r) + ball.beta) * r / (n - 2) * integral
    return J / ball.kappa + BT - 1


def tie(n, r, lo, hi, exact_outer):
    """The coupling in [lo, hi] at which the shell of inner radius r ties with the ball."""
    f = lambda beta: criterion(n, beta, r, exact_outer)
    assert f(lo) > 0 > f(hi)
    return mp.findroot(f, (mp.mpf(lo), mp.mpf(hi)), solver="illinois", tol=mp.mpf(10) ** (-mp.mp.dps + 15))


def part2():
    # Ranges of Theorems 2 and 3(2).
    L = lambda n: math.log(n) + math.log(math.log(n))
    U = lambda n: math.sqrt(n * math.log(n)) / 50.0
    n1 = first_dimension(lambda n: L(n) > model(n)[2], 8, 60000)
    n2 = first_dimension(lambda n: L(n) >= model(n)[0], 8, 60000)
    n3 = first_dimension(lambda n: U(n) >= L(n), 8, 60000)
    print("FLOAT  first n with d_n < L_n: %d, with b_n <= L_n: %d, with L_n <= U_n: %d" % (n1, n2, n3))
    assert (n1, n2, n3) == (14427, 15008, 39578)

    # Controls for the shell criterion.
    mp.mp.dps = 40
    # (i) The planar critical pair of Dai, Sun and Zhang (arXiv:2612.09325, Theorem 1.1).
    beta_c, a_c = mp.mpf("4.111530371727139"), mp.mpf("0.1253890622106204206")
    v0 = criterion(2, beta_c, a_c, True)
    assert abs(v0) < mp.mpf("1e-14")
    assert criterion(2, beta_c - mp.mpf("1e-6"), a_c, True) > 0 > criterion(2, beta_c + mp.mpf("1e-6"), a_c, True)
    assert criterion(2, beta_c, a_c - mp.mpf("0.01"), True) > 0 and criterion(2, beta_c, a_c + mp.mpf("0.01"), True) > 0
    print("FLOAT  control n = 2: criterion at the planar critical pair of Dai-Sun-Zhang = %s" % mp.nstr(v0, 3))
    # (ii) Dimension three, where the radial solutions are elementary.
    r0 = mp.mpf("0.15")
    R0 = (1 + r0**3) ** (mp.mpf(1) / 3)
    def elementary(beta):
        k = mp.findroot(lambda k: k * mp.coth(k) - 1 - beta, mp.sqrt(3 * beta + beta**2))
        slope = (1 / r0 - beta) / k
        phi = mp.cosh(k * (R0 - r0)) + slope * mp.sinh(k * (R0 - r0))
        dphi = k * mp.sinh(k * (R0 - r0)) + k * slope * mp.cosh(k * (R0 - r0))
        return dphi / phi - 1 / R0 - beta
    t3 = tie(3, r0, 3, 5, True)
    t3e = mp.findroot(elementary, (mp.mpf(3), mp.mpf(5)), solver="illinois", tol=mp.mpf("1e-30"))
    assert abs(t3 - t3e) < mp.mpf("1e-20")
    print("FLOAT  control n = 3, inner radius 0.15: tie at %s by the criterion and by elementary functions" % mp.nstr(t3, 12))
    # (iii) The two evaluations of the criterion agree where both apply. The outer coefficient A is a
    # difference of two numbers that agree to about 80 digits, hence the working precision.
    mp.mp.dps = 200
    b, p, d = model_mp(128)
    va, vb = criterion(128, d, p, True), criterion(128, d, p, False)
    assert abs(va - vb) < mp.mpf("1e-60")
    print("FLOAT  control n = 128: exact and simplified criterion differ by %s" % mp.nstr(abs(va - vb), 3))

    # Table 1.
    mp.mp.dps = 50
    print("FLOAT  Table 1. tie = coupling at which the shell of inner radius p_n ties with the ball,")
    print("       c = (tie - d_n) n^2 / b_n^3, K = (1-p^2)^2/2 + (1/3 - p^4 + 2p^6/3)/(1-p^2), e = (c - K) b_n,")
    print("       three = log n + (1/2) log log n + (1/2) log(2e), four = three + (2 log n)^(-1/2)")
    print("       n          b_n          p_n         d_n           c        K        e      d_n-three  d_n-four")
    rows = []
    for e2 in (7, 10, 13, 16, 20, 30):
        n = 2**e2
        b, p, d = model_mp(n)
        unit = b**3 / mp.mpf(n) ** 2
        beta_tie = tie(n, p, d - unit, d + 2 * unit, False)
        c = (beta_tie - d) / unit
        Kn = (1 - p**2) ** 2 / 2 + (mp.mpf(1) / 3 - p**4 + 2 * p**6 / 3) / (1 - p**2)
        three = mp.log(n) + mp.log(mp.log(n)) / 2 + mp.log(2 * mp.e) / 2
        four = three + 1 / mp.sqrt(2 * mp.log(n))
        rows.append((n, c, (c - Kn) * b))
        print("  2^%-2d %12.6f  %10.6f  %12.6f  %8.4f  %7.4f  %7.3f  %9.4f  %8.4f"
              % (e2, b, p, d, c, Kn, (c - Kn) * b, d - three, d - four))
        assert 0 < c < Kn
    # Check the scaled residual e on these six rows, for comparison with Remark 16.
    assert all(-6 < e < -3 for _, _, e in rows)
    print("PASS")


if __name__ == "__main__":
    part1()
    part2()
