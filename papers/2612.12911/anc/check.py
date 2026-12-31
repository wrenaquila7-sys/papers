"""Finite checks for "The equality cases of the even functional Mahler inequality"
(W. Aquila, December 2026).

Run:  python3 check.py        (Python 3.9 or later, standard library only)

Every check is an assertion in exact rational arithmetic (fractions.Fraction).
The program prints four lines that start with PASS and then the line "PASS".
It runs in a few seconds. No proof in the paper depends on this program, and it
cannot certify the general statements. It replays the explicit constants and
some explicit one-dimensional cases.

Part 1  Constants of Section 4, Lemma 4 and Theorem 2, for dimensions 1 to 80.
Part 2  Lemma 3 and the inequality before (7) for explicit lifted bodies over
        the line, with both orientations of the lift.
Part 3  The example at the end of Section 6.
Part 4  The remark after Theorem 2 on the exponent in (2).
"""
from fractions import Fraction as Fr
from itertools import product
from math import comb, factorial


def part1():
    scales = 0
    betas = 0
    windows = 0
    for n in range(1, 81):
        N = n + 4
        kappa = Fr(n + 1, 2)
        # Section 4: p + 1 = L + kappa, m = L - kappa, and L^n >= (m+1)...(m+n).
        for m in (1, 2, 5, 31, 4 * N * N, 8 * N * N + 1):
            p = n + m
            L = m + kappa
            assert p + 1 == L + kappa and m == L - kappa
            prod = Fr(1)
            for j in range(1, n + 1):
                prod *= m + j
            assert L ** n >= prod and (L ** n == prod) == (n == 1)
            # For the scale L = m the quotient is below one.
            assert Fr(m) ** n < prod
            scales += 1
        # Lemma 4 at the threshold L = 4 N^2 and at a larger scale.
        assert 2 * kappa * kappa + kappa <= N * N
        assert kappa + 2 <= N and n + 4 <= N
        for L in (Fr(4 * N * N), Fr(4 * N * N) + Fr(1, 2), Fr(100 * N * N)):
            c = 1 - (kappa + 2) / L
            assert 0 < c <= 1 and c >= 1 - N / L
            assert L - kappa > 2 and L >= kappa + 2
            # exp(-kappa^2/L) > 1/2 follows from kappa^2/L <= 1/16 and e^(-t) >= 1 - t.
            assert kappa * kappa / L <= Fr(1, 16)
            assert (1 - N / L) ** (2 * N) >= 1 - 2 * N * N / L >= Fr(1, 2)
            for k in (2, 4):
                j = n + k
                value = Fr(factorial(j - 1), factorial(n - 1)) / c ** j
                for i in range(1, j + 1):
                    assert 1 - i / L >= 1 - N / L > 0
                    value /= 1 - i / L
                assert Fr(factorial(j - 1), factorial(n - 1)) <= N ** k
                assert value <= 2 * N ** k
                if L.denominator == 1 and n <= 6:
                    # The beta integral B(j, L - j) in factorial form.
                    integral = (Fr(factorial(j - 1), factorial(n - 1)) * (L / c) ** j
                                * Fr(factorial(int(L) - j - 1), factorial(int(L) - 1)))
                    assert integral == value
                betas += 1
            # Pointwise inequalities used in the proof of Lemma 4.
            for x in (Fr(0), Fr(1, 7), kappa, L / 2, L, 5 * L):
                assert (x * x + kappa * x) ** 2 + kappa * x * x <= 2 * x ** 4 + N * N * x * x
                if x >= L:
                    assert (x - kappa) / (L + x) >= 1 / x
                for d in (Fr(0), x / 3, x):
                    assert max(Fr(1), x / L) * min(d / L, Fr(1)) >= d / L
        # Theorem 2: the choice of the scale and the final constant.
        for S in (Fr(2 * n), Fr(n), Fr(1), Fr(1, 3), Fr(1, 10 ** 6), Fr(1, 10 ** 40)):
            lo = 48 * N ** 4 / S
            hi = 96 * N ** 4 / S
            assert lo > 4 * N * N and hi - lo > 1
            m = -((kappa - lo) // 1)          # the least integer m with m + kappa >= lo
            L = m + kappa
            assert m >= 1 and lo <= L <= hi and L - 1 < lo
            assert 3 * N ** 4 / L ** 2 <= S / (16 * L)
            bound = 1 + 3 * N ** 4 / L ** 2 - S / (8 * L)
            assert 1 - bound >= S / (16 * L) >= S * S / (1536 * N ** 4)
            windows += 1
    print("PASS part 1:", scales, "scales,", betas, "beta bounds and", windows,
          "choices of the scale, dimensions 1 to 80")


def part2():
    # Dimension n = 1, so p = m + 1. All integrals are over the half-line x >= 0.
    # First orientation: psi(y) = (|y| - a)_+ and phi(x) = a|x| on [-1, 1], +infinity outside.
    # Then F(x) = a|x| + L(|x| - 1)_+ and the radius of the fibre of the polar body
    # over x/L is r(x) = 1 - a x/L for 0 <= x <= e, and 0 for x > e, where e = L/(L + a).
    # Second orientation: the roles of the two functions are exchanged.
    cases = 0
    equal_first = 0
    equal_second = 0
    for m, L, a in product(range(1, 17), (Fr(1, 3), Fr(2), Fr(11, 2), Fr(90)),
                           (Fr(0), Fr(1, 5), Fr(2), Fr(21), Fr(90), Fr(200))):
        p = m + 1
        e = L / (L + a)
        # A from the radius, by expanding (1 - a x/L)^m.
        A = sum(comb(m, j) * (-a / L) ** j * e ** (j + 1) / (j + 1) for j in range(m + 1))
        # (4): (m/p) times the integral of (1 + F/L)^(-p), inner part and tail.
        inner = Fr(1) if a == 0 else (1 - e ** (p - 1)) * L / (a * (p - 1))
        tail = e ** p / (p - 1)
        assert A == Fr(m, p) * (inner + tail)
        assert A != Fr(m, p) * inner                      # the tail cannot be dropped
        # (6), which here is also the right side of (5), since d_phi = 0 on [0, 1].
        div = Fr(1) if a == 0 else (1 - e ** p) * L / (a * p)
        assert A == div
        # Symmetric Mahler inequality for the lifted body, as A * B >= L * m!/p! = L/p,
        # where B is the integral of (1 - psi/L)_+^m over the half-line.
        Bvol = a + L / p
        assert A * Bvol >= L / p
        if A * Bvol == L / p:
            assert a == 0
            equal_first += 1
        # Second orientation: f(x) = (|x| - a)_+, conjugate a|y| on [-1, 1].
        ymax = Fr(1) if a <= L else L / a                  # the cap a|y| <= L
        alpha = ymax                                       # truncated conjugate alpha (|x| - a)_+
        A2 = Fr(m, p) * (a + L / (alpha * (p - 1)))        # (4)
        div2 = a + max(Fr(0), 1 - a / L) * L / p           # (6), below the right side of (5) here if a > 0, since then d_phi is not 0
        assert A2 == div2
        # If a < L, r(x) = min(1, (L - x)/(L - a))_+.
        # If a >= L, r(x) is the indicator of [0, a] on the half-line.
        radius = a + (L - a) / p if a < L else a
        assert A2 == radius
        B2 = ymax if a == 0 else (1 - (1 - a * ymax / L) ** p) * L / (a * p)
        assert A2 * B2 >= L / p
        if A2 * B2 == L / p:
            assert a == 0 or a >= L
            equal_second += 1
        else:
            assert 0 < a < L
        cases += 2
    print("PASS part 2:", cases, "one-dimensional lifted bodies,", equal_first, "and",
          equal_second, "of them with equality in the symmetric Mahler inequality")


def part3():
    # One coordinate of the example: densities e^(-|x|)/2 and e^(-k(|x|-1)_+)/(2(1+1/k)).
    count = 0
    for k in (Fr(1, 9), Fr(1, 2), Fr(1), Fr(3), Fr(17, 5), Fr(1000)):
        mass = 2 + 2 / k                                   # integral of e^(-k(|x|-1)_+)
        assert mass == 2 * (1 + 1 / k)
        mean_potential = (2 / k) / mass                    # mean of k(|x|-1)_+
        assert mean_potential == 1 / (k + 1)
        outer = (2 / k) / mass                             # mass of |x| > 1, moved to +k and -k
        assert outer == 1 / (k + 1) and outer / 2 == 1 / (2 * k + 2)
        lower = k * outer                                  # coupling with equal signs
        upper = k * outer                                  # g = indicator of [-1, 1], g* = |y|
        assert lower == upper == k / (k + 1)
        # Entropies are -1 - log 2 and -1/(k+1) - log(2(1+1/k)). The gap is
        # -log 4 - 2 + T + 1 + log 2 + 1/(k+1) + log(2(1+1/k)).
        rational_part = -2 + k / (k + 1) + 1 + 1 / (k + 1)
        assert rational_part == 0
        inside_log = Fr(1, 4) * 2 * (2 * (1 + 1 / k))
        assert inside_log == 1 + 1 / k
        count += 1
    print("PASS part 3:", count, "values of k, gap log(1 + 1/k) per coordinate")


def part4():
    # M(phi_eps)/4^n = e_n(eps) J_n(eps) with e_n(eps) = sum_{j<=n} eps^j/j! and
    # J_n(eps) = n int_0^1 r^(n-1) e^(-eps r) dr = sum_i (-eps)^i n/((n+i) i!).
    count = 0
    for n in range(1, 13):
        # n int r^(n-1) (1-r) dr = 1/(n+1) and n int r^(n-1) (1-r)^2 dr = 2/((n+1)(n+2)).
        assert n * (Fr(1, n) - Fr(1, n + 1)) == Fr(1, n + 1)
        second = n * (Fr(1, n) - Fr(2, n + 1) + Fr(1, n + 2))
        assert second == Fr(2, (n + 1) * (n + 2)) <= Fr(1, n + 1)
        for eps in (Fr(1), Fr(1, 2), Fr(1, 10), Fr(1, 100), Fr(1, 10 ** 6)):
            e_n = sum(eps ** j / factorial(j) for j in range(n + 1))
            terms = [eps ** i * n / ((n + i) * factorial(i)) for i in range(42)]
            assert all(terms[i] > terms[i + 1] for i in range(41))
            upper = sum((-1) ** i * terms[i] for i in range(41))     # ends with a plus sign
            lower = upper - terms[41]
            assert lower < upper
            assert e_n * upper <= 1 + (eps + eps * eps) / (n + 1)
            assert e_n * lower > 1                                   # the product exceeds 4^n
            # mass of the set 2 eps H, and the resulting lower bound for the gap
            assert (2 * eps) ** n / (factorial(n) * e_n) <= (2 * eps) ** n / factorial(n)
            count += 1
    print("PASS part 4:", count, "pairs (n, eps)")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    print("PASS")
