#!/usr/bin/env python3
"""Arithmetic, closures, examples and an experiment for the paper on lattice-convex sets that miss a residue class.

Usage:  python3 missed.py            (prints the five parts and the checks, about one minute on one core)

For a finite lattice-convex set A in Z^3 and q >= 1, N_q(A) is the number of classes modulo q that A meets. A pair
(r, s) with r < s is monotone if N_s(A) / s^3 <= N_r(A) / r^3 for every such A.

Part 1  the numerical facts quoted in the proofs
Part 2  the finite facts quoted in Section 8 on the modulus 3 and in Remark 7.6
Part 3  the closures of Section 12 from one list of named families, computed in two ways
Part 4  the examples and the simplices S_(3,r)
Part 5  the ratio N_(jr) / (j^2 N_r) on families of sets given by inequalities (Section 3.7), then
        N_s / s^3 <= N_r / r^3 for pairs of Theorem 1.5(b) and the cells of Proposition 13.1

All tests use exact integer or rational arithmetic. Every line that begins with CHECK states a fact, and the program
stops with the exit status 1 at the first one that does not hold.
"""
import hashlib
import sys
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, gcd

NCHECK = 0


def check(text, ok):
    global NCHECK
    NCHECK += 1
    print("CHECK  %s: %s" % (text, "yes" if ok else "NO"))
    if not ok:
        print("A CHECK FAILED")
        sys.exit(1)


def ranges(values):
    """a sorted list of integers as a short string, runs of at least three written as a-b"""
    out, i = [], 0
    while i < len(values):
        k = i
        while k + 1 < len(values) and values[k + 1] == values[k] + 1:
            k += 1
        if k - i >= 2:
            out.append("%d-%d" % (values[i], values[k]))
        else:
            out.extend(str(v) for v in values[i:k + 1])
        i = k + 1
    return ", ".join(out) if out else "none"


def pairs_text(pairs):
    return " ".join("(%d,%d)" % p for p in pairs) if pairs else "none"


def frac_text(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def ceil_div(a, b):
    return -((-a) // b)


def L(r):
    return comb(r + 3, 3) - 3


def least_prime(r):
    p = 2
    while r % p:
        p += 1
    return p


def is_prime(r):
    return r >= 2 and least_prime(r) == r


def icbrt(n):
    """the integer part of the cube root of an integer n >= 0"""
    x = int(round(n ** (1.0 / 3))) if n > 0 else 0
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


def cube_root_digits(c, k):
    """the cube root of a positive rational c truncated to k decimals, as a string"""
    c = Fraction(c)
    n = icbrt(c.numerator * 10 ** (3 * k) // c.denominator)
    s = str(n)
    return s[:-k] + "." + s[-k:]


def decimal_digits(c, k):
    """a positive rational c truncated to k decimals, as a string"""
    c = Fraction(c)
    n = c.numerator * 10 ** k // c.denominator
    s = str(n).rjust(k + 1, "0")
    return s[:-k] + "." + s[-k:]


# ------------------------------------------------------------------------------------------------------------------
# Part 1.  Numerical facts quoted in the proofs.
# ------------------------------------------------------------------------------------------------------------------
def kneser_low(m, h, j):
    """the lower bound (j ceil(m / h) - j + 1) h for |jX| of Lemma 2.11 when |X| = m and the stabiliser has order h"""
    return (j * ceil_div(m, h) - j + 1) * h


def part1():
    print("PART 1.  Numerical facts quoted in the proofs")
    # L_r
    print("  L_r for r = 3, ..., 13: %s" % " ".join(str(L(r)) for r in range(3, 14)))
    check("L_3 = 17, L_4 = 32, L_5 = 53, L_6 = 81", [L(r) for r in range(3, 7)] == [17, 32, 53, 81])
    # the proof of Theorem 1.5(a)
    check("in the proof of Theorem 1.5(a): (j - 1)^3 - j^2 = j^2 (j - 4) + 3 j - 1 > 0 for j = 4, ..., 50",
          all((j - 1) ** 3 - j * j == j * j * (j - 4) + 3 * j - 1 > 0 for j in range(4, 51)))
    check("Theorem 1.5(a): for 2 <= r < s <= 300 the condition s <= j r and s^3 >= j^2 r^3 for some j >= 2 holds "
          "exactly when 4 r^3 <= s^3 <= 8 r^3 or s^3 >= 9 r^3",
          all(every_multiplier(r, s) == part_a(r, s) for s in range(3, 301) for r in range(2, s)))
    # the proof of Theorem 1.5(b) in Section 13 and the paragraph after it
    check("in the proof of Theorem 1.5(b) in Section 13: 19^3 = 6859 >= 5324 = 4 * 11^3 and 23^3 = 12167 "
          ">= 11979 = 9 * 11^3",
          19 ** 3 == 6859 >= 5324 == 4 * 11 ** 3 and 23 ** 3 == 12167 >= 11979 == 9 * 11 ** 3)
    check("in the same proof: for 12 <= r <= 300 and 8 <= k <= 300 the inequality (r - 3) k >= 8 (r - 3) >= 6 r holds, that is, "
          "r k >= 3 (2 r + k), and the pair (r, r + k) is one of Theorem 1.5(b)",
          all((r - 3) * k >= 8 * (r - 3) >= 6 * r and r * k >= 3 * (2 * r + k) and part_b(r, r + k)
              for r in range(12, 301) for k in range(8, 301)))
    check("in the same proof: for 2 <= r <= 11 and s - r >= 8 (s <= 300) the pair is one of part (a), with s^3 >= 4 r^3 "
          "if s <= 2 r and s^3 >= 9 r^3 if s > 2 r",
          all(part_a(r, s) and (s ** 3 >= 4 * r ** 3 if s <= 2 * r else s ** 3 >= 9 * r ** 3)
              for r in range(2, 12) for s in range(r + 8, 301)))
    check("the pairs (6 k, 6 k + 6): both sides of the inequality of part (b) are equal to 36 k, for 1 <= k <= 100",
          all(6 * k * 6 == 36 * k == 3 * (12 * k + 6 - gcd(6 * k, 6 * k + 6)) for k in range(1, 101)))
    check("for 2 <= r < s <= 300 every pair with s - r >= 8 is a pair of part (a) or of part (b) of Theorem 1.5",
          all(pair_of_theorem(r, s) for s in range(3, 301) for r in range(2, s - 7)))
    mid = [(r, s) for s in range(3, 301) for r in range(2, s) if 8 * r ** 3 < s ** 3 < 9 * r ** 3]
    check("after that proof: 25^3 = 15625 >= 15552 = 9 * 12^3, and (2 r + 1)^3 >= 9 r^3 exactly for r <= 12 (r <= 300)",
          25 ** 3 == 15625 >= 15552 == 9 * 12 ** 3
          and all(((2 * r + 1) ** 3 >= 9 * r ** 3) == (r <= 12) for r in range(1, 301)))
    check("for s <= 300 every pair with 8 r^3 < s^3 < 9 r^3 is a pair of Theorem 1.5(b), the first of them is "
          "(13, 27), and each of them has s >= 2 r + 1, r >= 13 and s - r > r (%d pairs)" % len(mid),
          mid and all(part_b(r, s) and s >= 2 * r + 1 and r >= 13 and s - r > r for (r, s) in mid)
          and min(mid, key=lambda p: (p[1], p[0])) == (13, 27) and min(mid) == (13, 27))
    check("every pair (12, s) with 20 <= s <= 1000 is a pair of Theorem 1.5, and (12, 19) is a pair of neither part",
          all(pair_of_theorem(12, s) for s in range(20, 1001)) and not pair_of_theorem(12, 19))
    # the integers of Section 14
    ks = range(2, 151)
    check("in the proof of Theorem 14.1: binom(r + 2, 2) - 2 = 2 k^2 + 5 k + 1 for r = 2 k + 1, k = 2, ..., 150",
          all(comb(2 * k + 3, 2) - 2 == 2 * k * k + 5 * k + 1 for k in ks))
    check("in its last display, for r = 2 k + 1 with 2 <= k <= 150: 2 k^2 + 5 k + 1 + k (R - 1) - r R = 2 k^2 + 4 k + 1 - (k + 1) R "
          ">= k for 1 <= R <= r, with equality at R = r, and 2 k^2 + 5 k + 1 + k r - r^2 = 2 k, so that binom(r + 2, 2) - 2 + "
          "k min(r, R - 1) >= r min(r, R) for 1 <= R <= 3 r",
          all(2 * k * k + 5 * k + 1 + k * (R - 1) - (2 * k + 1) * R == 2 * k * k + 4 * k + 1 - (k + 1) * R >= k
              for k in ks for R in range(1, 2 * k + 2))
          and all(2 * k * k + 4 * k + 1 - (k + 1) * (2 * k + 1) == k for k in ks)
          and all(2 * k * k + 5 * k + 1 + k * (2 * k + 1) - (2 * k + 1) ** 2 == 2 * k for k in ks)
          and all(comb(2 * k + 3, 2) - 2 + k * min(2 * k + 1, R - 1) >= (2 * k + 1) * min(2 * k + 1, R)
                  for k in ks for R in range(1, 6 * k + 4)))
    check("the case r = 5 of that proof: k = 2, h = 25, binom(7, 2) - 2 = 19 and 19 + 10 = 29 > 25",
          comb(7, 2) - 2 == 19 and 19 + 10 == 29 > 25 == 5 ** 2)
    tri = [(i, j) for i in range(6) for j in range(6) if i + j <= 5]
    cls = {(i % 5, j % 5) for (i, j) in tri}
    same = [p for p in tri if (p[0] % 5, p[1] % 5) == (0, 0)]
    check("Lemma 14.3(b): the points 5 t_1 + i (t_2 - t_1) + j (t_3 - t_1) with i, j >= 0 and i + j <= 5 are 21, and "
          "for a basis t_2 - t_1, t_3 - t_1 of Z^2 their classes modulo 5 are 19, the classes of (i, j) = (0, 0), (5, 0), (0, 5) "
          "being the only ones that coincide",
          len(tri) == 21 and len(cls) == 19 and sorted(same) == [(0, 0), (0, 5), (5, 0)]
          and len(tri) - len(cls) == len(same) - 1)
    check("Corollary 14.9: (r - 1) / (r - 4) is 4 for r = 5, 2 for r = 7 and less than 2 for odd r with "
          "9 <= r <= 301, and at most r - 1 for every odd r with 5 <= r <= 301",
          Fraction(4, 1) == Fraction(5 - 1, 5 - 4) and Fraction(7 - 1, 7 - 4) == 2
          and all(Fraction(r - 1, r - 4) < 2 for r in range(9, 302, 2))
          and all(Fraction(r - 1, r - 4) <= r - 1 for r in range(5, 302, 2)))
    roots = [(Fraction(4), 3), (Fraction(9), 3)]
    expected_roots = ["1.587", "2.080"]
    # Proposition 12.4 and Table 3
    rows = {"(n + 1) / 2": [9, 9, 10, 10, 11, 11, 12, 12, 13, 13], "3 (n + 3) / 6": [9, 9, 9, 9, 12, 12, 12, 12, 12, 12],
            "9 (n + 9) / 18": [9] * 10, "kappa": [9, 9, 10, 10, 12, 12, 12, 12, 13, 13],
            "8 kappa": [72, 72, 80, 80, 96, 96, 96, 96, 104, 104], "32 n / 7": [77, 82, 86, 91, 96, 100, 105, 109, 114, 118]}
    ns = range(17, 27)
    kappa = [max((n + 1) // 2, 3 * ((n + 3) // 6), 9 * ((n + 9) // 18)) for n in ns]
    check("Table 3: the six rows for 17 <= n <= 26",
          [(n + 1) // 2 for n in ns] == rows["(n + 1) / 2"] and [3 * ((n + 3) // 6) for n in ns] == rows["3 (n + 3) / 6"]
          and [9 * ((n + 9) // 18) for n in ns] == rows["9 (n + 9) / 18"] and kappa == rows["kappa"]
          and [8 * k for k in kappa] == rows["8 kappa"] and [32 * n // 7 for n in ns] == rows["32 n / 7"])
    check("Proposition 12.4: kappa(n) is the largest c with (2 ceil(c / h) - 1) h <= n for some h in 1, 3, 9, "
          "and 8 kappa(n) <= 32 n / 7 with equality only for n = 21, for 17 <= n <= 26",
          kappa == [max(c for c in range(1, 28) if any(kneser_low(c, h, 2) <= n for h in (1, 3, 9))) for n in ns]
          and all(7 * 8 * k <= 32 * n and (7 * 8 * k == 32 * n) == (n == 21) for n, k in zip(ns, kappa)))
    check("Section 12: (3, 5) is a pair of the family with the constant 32/7, since 7 * 5^3 = 875 >= 864 = 32 * 3^3",
          7 * 5 ** 3 == 875 >= 864 == 32 * 3 ** 3 and from_three(3, 5))
    # Remark 3.10: the largest size of a set S with h S != G, by the formula over the divisors q of n = |G|
    def largest_formula(n, h):
        return max((((q - 2) // h) + 1) * n // q for q in range(1, n + 1) if n % q == 0)

    def largest_brute(moduli, h):
        """the largest |S| with h S != G for G the product of the cyclic groups Z / m, m in moduli, by trying all S"""
        G = list(product(*[range(m) for m in moduli]))
        best = 0
        for mask in range(1, 1 << len(G)):
            S = [G[i] for i in range(len(G)) if mask >> i & 1]
            if len(S) <= best:
                continue
            hs = {tuple([0] * len(moduli))}
            for _ in range(h):
                hs = {tuple((a[i] + b[i]) % moduli[i] for i in range(len(moduli))) for a in hs for b in S}
            if len(hs) < len(G):
                best = len(S)
        return best
    groups = [(p, [p ** k]) for p in (2, 3, 5) for k in range(1, 7) if p ** k <= 81]
    groups += [(p, [p] * k) for p in (2, 3, 5) for k in range(2, 7) if p ** k <= 81]
    small = [(p, ms) for (p, ms) in groups if len(list(product(*[range(m) for m in ms]))) <= 9]
    check("Remark 3.10: for h = p and the groups Z / p^k and (Z / p)^k with p = 2, 3, 5 and order at most 81 the "
          "largest of the numbers (floor((q - 2) / h) + 1) n / q over the divisors q of n is n / p, and for Z / 6 with h = 3 "
          "it is 3, larger than 6 / 3",
          all(largest_formula(len(list(product(*[range(m) for m in ms]))), p)
              == len(list(product(*[range(m) for m in ms]))) // p for (p, ms) in groups)
          and largest_formula(6, 3) == 3 > 6 // 3)
    check("the same numbers by trying every subset S, for the groups of order at most 9 among them and for Z / 6 with h = 3: "
          "the largest |S| with h S != G is n / p, and 3 for Z / 6",
          all(largest_brute(ms, p) == len(list(product(*[range(m) for m in ms]))) // p for (p, ms) in small)
          and largest_brute([6], 3) == 3)
    print("  cube roots, truncated: %s" % "   ".join("(%s)^(1/3) = %s..." % (frac_text(c), cube_root_digits(c, k))
                                                  for c, k in roots))
    check("the cube roots quoted in the introduction: %s" % ", ".join(
        "(%s)^(1/3) = %s..." % (frac_text(c), e) for (c, k), e in zip(roots, expected_roots)),
          [cube_root_digits(c, k) for c, k in roots] == expected_roots)
    print()


# ------------------------------------------------------------------------------------------------------------------
# Part 2.  The finite facts quoted in the section on the moduli 5 and 7.  [m] is the residue of m in {0, ..., p - 1}.
# ------------------------------------------------------------------------------------------------------------------
def digits(p):
    return "".join(str(x % 3) for x in p)


def part2_modulus_three():
    """the finite facts of the section on the modulus three in the proof of the doubling theorem"""
    print("  the finite facts of Section 8")
    K0 = [(1, 0, 0), (0, 1, 0), (-1, -1, 0), (0, 0, 1)]

    def in_tK0(p, t):
        x, y, z = p
        return 0 <= z <= t and max(x + y, y - 2 * x, x - 2 * y) <= t - z
    ok = True
    for t in range(1, 10):
        pts = set(hull_points([tuple(t * c for c in v) for v in K0]))
        box = product(range(-2 * t - 1, 2 * t + 2), range(-2 * t - 1, 2 * t + 2), range(-1, t + 2))
        ok = ok and all((p in pts) == in_tK0(p, t) for p in box)
    check("a point (x, y, z) lies in t K_0 exactly when 0 <= z <= t and max(x + y, y - 2x, x - 2y) <= t - z (lattice "
          "points, t = 1, ..., 9, against the facets of the convex hull)", ok)
    five = [(0, 0, 0)] + K0
    check("Section 8: the lattice points of K_0 are its four vertices and 0, and the five tetrahedra on four "
          "of these five points have the normalised volumes 3, 1, 1, 1, 0 (the volume vector (-3, 1, 1, 1, 0))",
          sorted(hull_points(K0)) == sorted(five) and five_dets(five) == [3, 1, 1, 1, 0])
    table9 = {(0, 0): (-1, 1), (0, 1): (-1, 4), (0, 2): (-1, -2), (1, 0): (2, 1), (1, 1): (2, 4), (1, 2): (2, -2),
              (2, 0): (5, 1), (2, 1): (-4, -5), (2, 2): (-4, -2)}
    check("Lemma 8.3: the nine points (x, y, 1) of the table lie in 9 K_0 and have x = -1 + 3 alpha and "
          "y = 1 + 3 beta modulo 9",
          all(in_tK0((x, y, 1), 9) and (x - (-1 + 3 * a)) % 9 == 0 and (y - (1 + 3 * b)) % 9 == 0
              for (a, b), (x, y) in table9.items()))
    P3 = [p for p in product(range(-7, 8), range(-7, 8), range(0, 4)) if in_tK0(p, 3)]
    occ = sorted({digits(p) for p in P3})
    expected = sorted([a + b + "0" for a in "012" for b in "012"]
                      + [a + b + "1" for a in "012" for b in "012" if a + b + "1" not in ("211", "121")]
                      + ["002", "102", "012", "222"])
    print("    the classes of the lattice points of 3 K_0: %d, %s" % (len(occ), " ".join(occ)))
    check("the lattice points of 3 K_0 meet exactly 20 classes modulo 3: the nine with last digit 0, the seven with last "
          "digit 1 other than 211 and 121, and 002, 102, 012, 222", occ == expected and len(occ) == 20)
    g0 = (-1, 1, 1)
    seven = sorted({a + b + c for a in "012" for b in "012" for c in "012"} - set(occ))
    check("the classes of g_0 and -g_0 are 211 and 122, and the classes not met are 211, 122, 022, 112, 121, 202, 212, so "
          "20 <= n <= 25", digits(g0) == "211" and digits(tuple(-x for x in g0)) == "122"
          and seven == sorted(["211", "122", "022", "112", "121", "202", "212"]) and 27 - 7 == 20 and 27 - 2 == 25)

    def cap(n):
        return max(m for m in range(1, 28) if min(kneser_low(m, h, 2) for h in (1, 3, 9)) <= n)
    check("the Kneser minima for h = 1, 3, 9: 21, 21, 27 for |S| = 11, 23, 21, 27 for |S| = 12, 25, 27, 27 for |S| = 13",
          [kneser_low(11, h, 2) for h in (1, 3, 9)] == [21, 21, 27] and [kneser_low(12, h, 2) for h in (1, 3, 9)] == [23, 21, 27]
          and [kneser_low(13, h, 2) for h in (1, 3, 9)] == [25, 27, 27])
    check("(C1): |S| <= 10 if n = 20, |S| <= 12 if 21 <= n <= 24, |S| <= 13 if n = 25",
          cap(20) == 10 and all(cap(n) == 12 for n in range(21, 25)) and cap(25) == 13)
    odd = [p for p in P3 if (p[0] % 2, p[1] % 2, p[2] % 2) == (0, 1, 0)]
    check("the lattice points of 3 K_0 that are congruent to (0, 1, 0) modulo 2 are (0, 1, 0), (0, -1, 0), (0, 3, 0), "
          "(2, 1, 0), (-2, -1, 0), (0, 1, 2), with the classes R = 010, 020, 000, 210, 120, 012",
          sorted(odd) == sorted([(0, 1, 0), (0, -1, 0), (0, 3, 0), (2, 1, 0), (-2, -1, 0), (0, 1, 2)])
          and [digits(p) for p in [(0, 1, 0), (0, -1, 0), (0, 3, 0), (2, 1, 0), (-2, -1, 0), (0, 1, 2)]]
          == ["010", "020", "000", "210", "120", "012"])
    G = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    R = [(0, 1, 0), (0, 2, 0), (0, 0, 0), (2, 1, 0), (1, 2, 0), (0, 1, 2)]

    def cl(sv):
        return tuple(int(ch) for ch in sv)

    def bound(Z, z):
        Zc = [cl(v) for v in Z]
        bad = set(Zc) | {tuple((-a[i] - b[i]) % 3 for i in range(3)) for a in Zc for b in R}
        T = [g for g in G if g not in bad]
        zz = cl(z)
        inter = [x for x in T if tuple((-zz[i] - x[i]) % 3 for i in range(3)) in T]
        return len(T), Fraction(2 * len(T) - len(inter), 2)
    rows = [(["211", "122"], "211", 15, 11), (["211", "122", "022"], "211", 11, 10), (["211", "122", "112"], "122", 13, 10),
            (["211", "122", "121"], "211", 13, 10), (["211", "122", "202"], "211", 12, 10),
            (["211", "122", "212"], "122", 13, 10)]
    for skip, b in (("022", 9), ("112", 8), ("121", 9), ("202", 8), ("212", 8)):
        rows.append(([v for v in seven if v != skip], "211", {"022": 10, "112": 8, "121": 10, "202": 8, "212": 8}[skip], b))
    print("    Table 2: Z, z, |T_Z|, the bound |T_Z| - |T_Z cap (-z - T_Z)| / 2")
    good = True
    for Z, z, t, b in rows:
        tt, bb = bound(Z, z)
        print("      %-32s %s  %2d  %s" % (" ".join(Z), z, tt, frac_text(bb)))
        good = good and tt == t and bb == b
    check("Table 2: the eleven rows", good)
    rho = lambda p: (-p[1], p[0] - p[1], p[2])
    check("the map with e_1 -> e_2 -> -e_1 - e_2 -> e_1 and e_3 -> e_3 permutes the vertices of K_0, fixes the class of g_0, "
          "and maps the seven classes onto themselves",
          sorted(rho(v) for v in K0) == sorted(K0) and digits(rho(g0)) == "211"
          and sorted(digits(rho(cl(v))) for v in seven) == seven)
    # Remark 8.4, the first example: the lattice points of 3 K_0
    check("Remark 8.4: the lattice points of 3 K_0 are 34, pairwise incongruent modulo 6, they meet 20 classes "
          "modulo 3 and miss exactly 022, 112, 121, 122, 202, 211, 212, and 8 * 10 = 80 = 4 * 20",
          len(P3) == 34 and N(P3, 6) == 34 and N(P3, 3) == 20 and seven == ["022", "112", "121", "122", "202", "211", "212"]
          and 8 * cap(20) == 4 * 20)
    # the second example: the tetrahedron P and its dilate 3 P
    PV = [(1, 0, 0), (-1, 1, 0), (-1, 3, -3), (1, -2, 1)]
    Ppts = sorted(hull_points(PV))
    check("Remark 8.4: the lattice points of P are its four vertices, 0 and (0, 1, -1), pairwise incongruent "
          "modulo 2", Ppts == sorted(PV + [(0, 0, 0), (0, 1, -1)]) and N(Ppts, 2) == 6)
    A3 = hull_points([tuple(3 * c for c in v) for v in PV])
    missedP = sorted(set(product(range(3), repeat=3)) - classes(A3, 3))
    diffs = {tuple((a[i] - b[i]) % 3 for i in range(3)) for a in missedP for b in missedP}
    span = {(0, 0, 0)}
    while True:
        bigger = span | {tuple((x[i] + d[i]) % 3 for i in range(3)) for x in span for d in diffs}
        if bigger == span:
            break
        span = bigger
    fibre0 = sorted(tuple(c // 3 for c in p) for p in A3 if all(c % 3 == 0 for c in p))
    print("    3 P: %d lattice points, N_3 = %d, N_6 = %d, missed classes modulo 3: %s" % (
        len(A3), N(A3, 3), N(A3, 6), " ".join(digits(m) for m in missedP)))
    check("Remark 8.4: 3 P has 54 lattice points, pairwise incongruent modulo 6, N_3 = 23, the missed classes "
          "are 001, 002, 101, 202, their differences generate a subgroup of order 9, the fibre of the class of 0 is the set "
          "of the six lattice points of P, and 54 <= 92 = 4 * 23",
          len(A3) == 54 and N(A3, 6) == 54 and N(A3, 3) == 23 and [digits(m) for m in missedP] == ["001", "002", "101", "202"]
          and len(span) == 9 and fibre0 == Ppts and 54 <= 4 * 23 == 92)
    phi = lambda x: (x[0] + 2 * x[1] + 2 * x[2], 1 - x[0] + x[2], 3 * x[1] + 3 * x[2])
    EV = [(1, 0, 0), (-1, -1, 0), (1, 2, 3), (-1, 1, -3)]
    check("Remark 8.4: the affine map x -> (x_1 + 2 x_2 + 2 x_3, 1 - x_1 + x_3, 3 x_2 + 3 x_3) maps the vertices "
          "of P onto those of E_(6,3) and the six lattice points of P onto the six lattice points of E_(6,3)",
          sorted(phi(v) for v in PV) == sorted(EV) and sorted(phi(p) for p in Ppts) == sorted(hull_points(EV))
          and len(hull_points(EV)) == 6)
    # the linear part of the map, and the lattices that the lattice points of P and of E_(6,3) generate
    Mlin = [[1, 2, 2], [-1, 0, 1], [0, 3, 3]]

    def det3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

    def index_of(points):
        """the index in Z^3 of the lattice generated by the differences of the points (0 if it has rank < 3)"""
        d = [tuple(p[i] - points[0][i] for i in range(3)) for p in points[1:]]
        g = 0
        for a, b, c in combinations(d, 3):
            g = gcd(g, abs(det3([list(a), list(b), list(c)])))
        return g
    Epts = sorted(hull_points(EV))
    D = det3(Mlin)
    adj = [[Mlin[(c + 1) % 3][(r + 1) % 3] * Mlin[(c + 2) % 3][(r + 2) % 3]
            - Mlin[(c + 1) % 3][(r + 2) % 3] * Mlin[(c + 2) % 3][(r + 1) % 3] for c in range(3)] for r in range(3)]
    in_image = all(all(sum(adj[r][c] * (e[c] - phi((0, 0, 0))[c]) for c in range(3)) % D == 0 for r in range(3))
                   for e in Epts)
    check("Remark 8.4: the linear part of this map has the determinant -3, the differences of the six lattice "
          "points of P generate Z^3, those of the six lattice points of E_(6,3) generate a lattice of index 3, and the "
          "lattice points of E_(6,3) lie in the image of Z^3 under the map, which is the affine lattice of index 3 that "
          "they generate",
          D == -3 and index_of(Ppts) == 1 and index_of(Epts) == 3 and in_image
          and all(tuple(sum(Mlin[r][c] * x[c] for c in range(3)) + phi((0, 0, 0))[r] for r in range(3)) == phi(x)
                  for x in Ppts))
    sums = {20: 8 * 10, 21: 3 * 9 + 5 * 11, 22: 8 * 11, 23: 3 * 10 + 5 * 12, 24: 8 * 12, 25: 3 * 11 + 5 * 13}
    check("the final count: 80, 82, 88, 90, 96, 98 for n = 20, ..., 25, at most 4 n",
          [sums[n] for n in range(20, 26)] == [80, 82, 88, 90, 96, 98] and all(sums[n] <= 4 * n for n in sums))


def part2_odd_example():
    """Remark 7.6: the sets with a heavy class in a proper subgroup, at r = 5 and r = 7"""
    for r in (5, 7):
        tri = [(0, 0), (r, 0), (0, r)]
        V = [(a, b, c) for (a, b) in tri for c in (0, r)] + [(a, b, c) for a in (0, 2 * r - 1) for b in (0, 2 * r - 1)
                                                            for c in (1, r - 1)]
        A = hull_points(V)
        layers_ok = all(sorted((p[0], p[1]) for p in A if p[2] == c) == sorted((a, b) for a in range(r + 1)
                                                                              for b in range(r + 1 - a)) for c in (0, r))
        layers_ok = layers_ok and all(sorted((p[0], p[1]) for p in A if p[2] == c)
                                      == [(a, b) for a in range(2 * r) for b in range(2 * r)] for c in range(1, r))
        layers_ok = layers_ok and all(0 <= p[2] <= r for p in A)
        occ = classes(A, r)
        missed = sorted(set(product(range(r), repeat=3)) - occ)
        expected_missed = sorted((i, j, 0) for i in range(r) for j in range(r) if i + j > r)
        # the subgroup generated by the differences of the missed classes
        diffs = {tuple((a[i] - b[i]) % r for i in range(3)) for a in missed for b in missed}
        span = {(0, 0, 0)}
        while True:
            bigger = span | {tuple((x[i] + d[i]) % r for i in range(3)) for x in span for d in diffs}
            if bigger == span:
                break
            span = bigger
        K = {(i, j, 0) for i in range(r) for j in range(r)}
        # the labels: for each class pi modulo 2 the classes modulo r of the points of A in pi
        lab = {}
        for p in A:
            lab.setdefault(tuple(x % 2 for x in p), set()).add(tuple(x % r for x in p))
        f = {}
        for pi, L in lab.items():
            for v in L:
                f[v] = f.get(v, 0) + 1
        heavy = sorted(v for v in f if f[v] > 4)
        count = {}
        for p in A:
            v = tuple(x % r for x in p)
            count[v] = count.get(v, 0) + 1
        fibre0 = sorted(tuple(x // r for x in p) for p in A if all(x % r == 0 for x in p))
        n0 = len([v for v in occ if v[2] == 0])
        u = ((r + 1) // 2, (r + 1) // 2, 0)
        twou = tuple((2 * x) % r for x in u)
        nr, n2r = N(A, r), N(A, 2 * r)
        print("    r = %d: %d lattice points, N_r = %d, N_2r = %d, %d missed classes, n_0 = %d, heavy classes %s" % (
            r, len(A), nr, n2r, len(missed), n0, heavy))
        check("Remark 7.6, r = %d: the points of A with the third coordinate 0 or r are the lattice points of "
              "Delta_r x {0, r}, and for each third coordinate 1, ..., r - 1 they are the (2 r)^2 points of the square" % r,
              layers_ok)
        check("Remark 7.6, r = %d: A misses exactly the classes of (i, j, 0) with 0 <= i, j < r and i + j > r, their "
              "differences generate the subgroup K of the classes (i, j, 0), and G / K is cyclic of order r" % r,
              missed == expected_missed and span == K and len(K) == r * r)
        check("Remark 7.6, r = %d: the class of 0 contains the six vertices of Delta_r x {0, r}, which lie in six classes "
              "modulo 2, and it is the only class that meets more than four classes modulo 2. Every other occupied class in K "
              "contains two points of A and every class outside K contains four" % r,
              count[(0, 0, 0)] == 6 and f[(0, 0, 0)] == 6 and heavy == [(0, 0, 0)]
              and all(count[v] == 2 for v in occ if v[2] == 0 and v != (0, 0, 0))
              and all(count[v] == 4 for v in occ if v[2] != 0) and len(occ) == r ** 3 - len(missed))
        check("Remark 7.6, r = %d: the fibre of the class of 0 consists of 0, e_1, e_2, e_3, e_1 + e_3, e_2 + e_3, whose "
              "images in G / K are 0 and the generator 1 (the case (7.2))" % r,
              fibre0 == sorted([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1)])
              and sorted({b[2] % r for b in fibre0}) == [0, 1])
        check("Remark 7.6, r = %d: n_0 = %d = binom(r + 2, 2) - 2 (equality in (7.3)), and "
              "2 |Lambda_pi(0)| <= n_0 for every class pi modulo 2 (the first line of Step 5)" % (r, n0),
              n0 == comb(r + 2, 2) - 2 and all(2 * len([v for v in L if v[2] == 0]) <= n0 for L in lab.values()))
        check("Remark 7.6, r = %d: u = ((r + 1) / 2, (r + 1) / 2, 0) is missed and 2 u is the class of (1, 1, 0), which "
              "is occupied" % r, u in missed and twou == (1, 1, 0) and twou in occ)
        check("Remark 7.6, r = %d: N_r = %d and N_2r = %d <= 4 N_r" % (r, nr, n2r),
              n2r <= 4 * nr and (nr, n2r) == {5: (119, 442), 7: (328, 1248)}[r])


def part2_heavy_family():
    """Remark 7.6: the sets Psi_r for r = 7 and r = 9, from their definition"""
    for r in (7, 9):
        k = (r - 1) // 2
        box = [(x, y, z) for x in range(2 * r + 7) for y in range(2 * r + 7) for z in range(r - 1)]
        tri = [(2 + i, 2 + j, -1) for i in range(r + 1) for j in range(r + 1 - i)]
        strip = [(x, y, r - 1) for x in range(1, 2 * r + 5) for y in range(2, r)]
        V = ([(a, b, c) for a in (0, 2 * r + 6) for b in (0, 2 * r + 6) for c in (0, r - 2)]
             + [(2, 2, -1), (r + 2, 2, -1), (2, r + 2, -1)]
             + [(a, b, r - 1) for a in (1, 2 * r + 4) for b in (2, r - 1)])
        A = hull_points(V)
        occ = classes(A, r)
        holes = sorted(set(product(range(r), repeat=3)) - occ)
        diffs = {tuple((a[i] - b[i]) % r for i in range(3)) for a in holes for b in holes}
        span = {(0, 0, 0)}
        while True:
            bigger = span | {tuple((x[i] + d[i]) % r for i in range(3)) for x in span for d in diffs}
            if bigger == span:
                break
            span = bigger
        K = {(i, j, 0) for i in range(r) for j in range(r)}
        par = {}
        for p in A:
            par.setdefault(tuple(x % r for x in p), set()).add(tuple(x % 2 for x in p))
        heavy = sorted(v for v in par if len(par[v]) >= 5)
        v0 = (2, 2, r - 1)
        fib = [tuple((p[i] - (2, 2, -1)[i]) // r for i in range(3)) for p in A
               if all((p[i] - (2, 2, -1)[i]) % r == 0 for i in range(3))]
        images = sorted({b[2] % r for b in fib})
        coset = r - 1
        n0 = len([v for v in occ if v[2] == coset])
        lab = {}
        for p in A:
            lab.setdefault(tuple(x % 2 for x in p), set())
            if p[2] % r == coset:
                lab[tuple(x % 2 for x in p)].add(tuple(x % r for x in p))
        sizes = sorted(len(L) for L in lab.values())
        top = max(sizes)
        S0s = [L for L in lab.values() if len(L) == top]
        print("    r = %d: %d lattice points, %d holes, n_0 = %d, the eight |Lambda_pi(0)| %s, N_r = %d, N_2r = %d" % (
            r, len(A), len(holes), n0, sizes, N(A, r), N(A, 2 * r)))
        check("Remark 7.6, Psi_%d: the lattice points of the hull are exactly the points of the three sets, %d of them" % (
            r, len(A)), sorted(A) == sorted(set(box) | set(tri) | set(strip)) and len(A) == {7: 2772, 9: 5209}[r])
        check("Remark 7.6, Psi_%d: there are 2 r - 5 = %d holes, all in classes of points (x, y, -1), their differences "
              "generate the group K of the classes of the points (x, y, 0), and G / K is cyclic of order r" % (r, 2 * r - 5),
              len(holes) == 2 * r - 5 and all(h[2] == coset for h in holes) and span == K and len(K) == r * r)
        check("Remark 7.6, Psi_%d: exactly one class is heavy, the class of (2, 2, -1), it meets five classes modulo 2, and "
              "the points b with (2, 2, -1) + r b in Psi_r have exactly the two images 0 and a generator in G / K" % r,
              heavy == [v0] and len(par[v0]) == 5 and len(images) == 2 and images[0] == 0 and gcd(images[1], r) == 1)
        check("Remark 7.6, Psi_%d: n_0 = r^2 - 2 r + 5 = %d" % (r, r * r - 2 * r + 5), n0 == r * r - 2 * r + 5)
        check("Remark 7.6, Psi_%d: the eight numbers |Lambda_pi(0)| are %s, so 2 |S_0| = r^2 - r = %d and "
              "2 |S_0| - n_0 = r - 5 = %d" % (r, ", ".join(map(str, sizes)), r * r - r, r - 5),
              2 * top == r * r - r and 2 * top - n0 == r - 5 and len(sizes) == 8)
        ok6 = True
        bs, as_ = set(), set()
        for S0 in S0s:
            lev = sorted({c[1] for c in S0})
            mids = {(y + yy) * (r + 1) // 2 % r for y in lev for yy in lev}
            rest = sorted(set(range(r)) - mids)
            bs.add(len(lev))
            as_.add(len(rest))
            full = all(all((x, y, coset) in occ for x in range(r)) for y in mids)
            e = len([v for v in occ if v[2] == coset and v[1] in rest])
            ok6 = ok6 and len(lev) == k and len(mids) == 2 * k - 1 and rest == [0, 1] and full and e == 5
            ok6 = ok6 and n0 == (2 * k - 2) * r + r + 5
        check("Remark 7.6, Psi_%d: with the levels given by the second coordinate modulo r, each largest S_0 meets b = k = %d "
              "levels, their midpoint levels (y + y') / 2 are 2 b - 1 = %d in number and consist of occupied classes only, the "
              "two remaining levels are 0 and 1, they contain e = 5 occupied classes of the coset, and n_0 = (2 b - 2) r + r + 5"
              % (r, k, 2 * k - 1), ok6 and len(S0s) >= 1)
        # Step 6: theta from the three points b of the fibre with the image 0 in G / K
        zero = sorted(b for b in fib if b[2] % r == 0)
        ok_theta = zero == [(0, 0, 0), (0, 1, 0), (1, 0, 0)] and bs == {k} and as_ == {2}
        thetas = []
        for t1 in zero:
            t2, t3 = [t for t in zero if t != t1]
            theta = {0, (t2[1] - t1[1]) % r, (t3[1] - t1[1]) % r}
            thetas.append(sorted(theta))
            gen = {0}
            while True:
                bigger = gen | {(x + d) % r for x in gen for d in theta}
                if bigger == gen:
                    break
                gen = bigger
            sums = {0}
            for _ in range(k - 1):
                sums = {(x + d) % r for x in sums for d in theta}
            ok_theta = ok_theta and len(theta) == 2 and gen == set(range(r)) and len(sums) == k
        check("Remark 7.6, Psi_%d: in Step 6, for each choice of t_1 among the points 0, e_1, e_2 of the fibre with the "
              "image 0, the set theta = {0, y(t_2 - t_1), y(t_3 - t_1)} modulo r has exactly two elements (%s) and generates "
              "Z / r, and the sums of k - 1 = %d of its elements are k = %d in number, with b = k and a = 2 as above" % (
                  r, ", ".join("{%s}" % ", ".join(map(str, th)) for th in thetas), k - 1, k), ok_theta)
        p4 = tuple(x % 2 for x in (3, 3, -1))
        check("Remark 7.6, Psi_%d: the class modulo 2 of (3, 3, -1) has %d labels in the coset, at most (b - 1) r + 5 = %d, "
              "and every class modulo 2 has at most b r = %d labels there" % (r, len(lab[p4]), (k - 1) * r + 5, k * r),
              len(lab[p4]) <= (k - 1) * r + 5 and all(len(L) <= k * r for L in lab.values()))
        u = (0, 0, r - 1)
        w = tuple((2 * u[i] - v0[i]) % r for i in range(3))
        check("Remark 7.6, Psi_%d: the class u of (0, 0, -1) is a hole, and 2 u - v, the class of (r - 2, r - 2, r - 1), "
              "is occupied" % r, u in holes and w == (r - 2, r - 2, r - 1) and w in occ)
        check("Remark 7.6, Psi_%d: N_2r = %d <= %d = 4 N_r" % (r, N(A, 2 * r), 4 * N(A, r)),
              N(A, 2 * r) <= 4 * N(A, r) and (N(A, r), N(A, 2 * r)) == {7: (334, 1282), 9: (716, 2773)}[r])
        if r == 9:
            ok10 = True
            for S0 in S0s:
                for (a, b) in ((1, 0), (0, 1), (1, 1), (1, 2)):
                    if len({(a * c[0] + b * c[1]) % 3 for c in S0}) == 1:
                        ok10 = False
            check("Remark 7.6, Psi_9: no largest S_0 is contained in a coset of one of the four subgroups of index 3 of K",
                  ok10)


def part2_omega_1():
    """Remark 7.6: the set Omega_1 for r = 7, from its definition"""
    r = 7

    def triangle_points(a, b, c):
        lo = [min(p[i] for p in (a, b, c)) for i in (0, 1)]
        hi = [max(p[i] for p in (a, b, c)) for i in (0, 1)]
        out = []
        for x in range(lo[0], hi[0] + 1):
            for y in range(lo[1], hi[1] + 1):
                sides = [(q[0] - p[0]) * (y - p[1]) - (q[1] - p[1]) * (x - p[0]) for p, q in ((a, b), (b, c), (c, a))]
                if all(t >= 0 for t in sides) or all(t <= 0 for t in sides):
                    out.append((x, y))
        return out
    T1V = [(-3, -2), (7, 0), (0, 7)]
    T2V = [(-17, -8), (15, 20), (3, 12)]
    T1 = [(x, y, -1) for (x, y) in triangle_points(*T1V)]
    T2 = [(x, y, 6) for (x, y) in triangle_points(*T2V)]
    box = [(x, y, z) for x in range(-18, 17) for y in range(-9, 22) for z in range(6)]
    V = ([(x, y, -1) for (x, y) in T1V] + [(a, b, c) for a in (-18, 16) for b in (-9, 21) for c in (0, 5)]
         + [(x, y, 6) for (x, y) in T2V])
    Om = hull_points(V)
    occ = classes(Om, r)
    holes = sorted(set(product(range(r), repeat=3)) - occ)
    par = {}
    for p in Om:
        par.setdefault(tuple(x % r for x in p), set()).add(tuple(x % 2 for x in p))
    heavy = sorted(v for v in par if len(par[v]) >= 5)
    v = (0, 0, r - 1)
    vpts = sorted(p for p in Om if tuple(x % r for x in p) == v)
    fib = sorted(tuple((p[i] - (0, 0, -1)[i]) // r for i in range(3)) for p in Om
                 if all((p[i] - (0, 0, -1)[i]) % r == 0 for i in range(3)))
    g = (1, 2, 0)
    K = {tuple((t * g[i]) % r for i in range(3)) for t in range(r)}
    diffs = {tuple((a[i] - b[i]) % r for i in range(3)) for a in holes for b in holes}
    span = {(0, 0, 0)}
    while True:
        bigger = span | {tuple((x[i] + d[i]) % r for i in range(3)) for x in span for d in diffs}
        if bigger == span:
            break
        span = bigger

    def image(x):
        """the image in G / K of the class of x: K is spanned by (1, 2, 0), so (x_2 - 2 x_1, x_3) modulo r determines it"""
        return ((x[1] - 2 * x[0]) % r, x[2] % r)
    if not holes:
        check("Remark 7.6, Omega_1: some class modulo 7 is missed", False)
    hole_image = image(holes[0])
    coset = [w for w in product(range(r), repeat=3) if image(w) == hole_image]
    n0 = len([w for w in coset if w in occ])
    lab = {}
    for p in Om:
        lab.setdefault(tuple(x % 2 for x in p), set()).add(tuple(x % r for x in p))
    order = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    sizes = [len([w for w in lab.get(pi, set()) if image(w) == hole_image]) for pi in order]
    I_per = []
    for pi in order:
        cs = {((image(w)[0] - hole_image[0]) % r, (image(w)[1] - hole_image[1]) % r) for w in lab.get(pi, set())}
        pairs = {frozenset([c, ((-c[0]) % r, (-c[1]) % r)]) for c in cs if c != (0, 0) and ((-c[0]) % r, (-c[1]) % r) in cs}
        I_per.append(len(pairs))
    print("    Omega_1: %d lattice points, N_7 = %d, N_14 = %d, holes %s, n_0 = %d, |Lambda_pi(0)| %s, I = %d" % (
        len(Om), N(Om, 7), N(Om, 14), holes, n0, sizes, sum(I_per)))
    check("Remark 7.6, Omega_1: the lattice points of the hull are exactly the points of the three sets, "
          "%d + %d + %d = %d" % (len(T1), len(box), len(T2), len(Om)),
          sorted(Om) == sorted(set(T1) | set(box) | set(T2)) and len(T1) + len(box) + len(T2) == len(Om)
          and (len(T1), len(box), len(T2)) == (49, 6510, 55))
    check("Remark 7.6, Omega_1: N_7 = %d and N_14 = %d <= %d = 4 N_7" % (N(Om, 7), N(Om, 14), 4 * N(Om, 7)),
          N(Om, 14) <= 4 * N(Om, 7) and (N(Om, 7), N(Om, 14)) == (340, 1271))
    check("Remark 7.6, Omega_1: exactly three classes are missed, the classes of (3, 6, -1), (5, 3, -1), (6, 5, -1)",
          holes == sorted([(3, 6, 6), (5, 3, 6), (6, 5, 6)]))
    check("Remark 7.6, Omega_1: exactly one class is heavy, the class v of (0, 0, -1). Its points in Omega_1 are (0, 0, -1), "
          "(7, 0, -1), (0, 7, -1), (0, 7, 6), (7, 14, 6), they meet five classes modulo 2, and the points b with "
          "(0, 0, -1) + 7 b in Omega_1 are 0, e_1, e_2, (0, 1, 1), (1, 2, 1)",
          heavy == [v] and vpts == sorted([(0, 0, -1), (7, 0, -1), (0, 7, -1), (0, 7, 6), (7, 14, 6)]) and len(par[v]) == 5
          and fib == sorted([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 1, 1), (1, 2, 1)]))
    refl = {u: tuple((2 * u[i] - v[i]) % r for i in range(3)) for u in holes}
    check("Remark 7.6, Omega_1: for each missed class u the class 2 u - v is missed: (3, 6, -1) -> (6, 5, -1), "
          "(5, 3, -1) -> (3, 6, -1), (6, 5, -1) -> (5, 3, -1)",
          refl == {(3, 6, 6): (6, 5, 6), (5, 3, 6): (3, 6, 6), (6, 5, 6): (5, 3, 6)})
    quotient = {image(w) for w in product(range(r), repeat=3)}
    check("Remark 7.6, Omega_1: K is the group of the multiples of the class of (1, 2, 0), of order 7, the heavy class "
          "lies in the coset of the holes, and G / K has 49 elements, each of order 1 or 7, so G / K is not cyclic",
          span == K and len(K) == 7 and image(v) == hole_image and len(quotient) == 49
          and all(((7 * c[0]) % r, (7 * c[1]) % r) == (0, 0) for c in quotient))
    check("Remark 7.6, Omega_1: n_0 = %d, the occupied classes of the coset being those of (0, 0, -1), (1, 2, -1), "
          "(2, 4, -1), (4, 1, -1)" % n0,
          n0 == 4 and sorted(w for w in coset if w in occ) == sorted([(0, 0, 6), (1, 2, 6), (2, 4, 6), (4, 1, 6)]))
    check("Remark 7.6, Omega_1: the numbers |Lambda_pi(0)| for pi = 000, 001, 010, 011, 100, 101, 110, 111 are %s, each "
          "at most n_0 / 2, with the sum %d" % (", ".join(map(str, sizes)), sum(sizes)),
          sizes == [1, 2, 2, 2, 2, 2, 1, 0] and all(2 * t <= n0 for t in sizes) and sum(sizes) == 12)
    prim = all(gcd(gcd(abs(a[0] - b[0]), abs(a[1] - b[1])), abs(a[2] - b[2])) == 1 for a, b in combinations(fib, 2))
    five_points_line_check("Omega_1", r, vpts, (0, 0, -1), image, [(0, 0, 0), (1, 0, 0), (0, 1, 0)])
    check("Remark 7.6, Omega_1: the five points b have pairwise primitive differences and pairwise different images "
          "in G / K", prim and len({image(b) for b in fib}) == 5)
    check("Remark 7.6, Omega_1: the number I of the pairs (pi, {c, -c}) with c a nonzero element of G / K and labels of "
          "pi in both cosets c and -c (with the images of x - u for a hole u) is %d, three for each class pi" % sum(I_per),
          sum(I_per) == 24 and I_per == [3] * 8)


def polygon_points(vertices):
    """the lattice points of the convex hull of points of Z^2"""
    pts = sorted(set(vertices))

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    lo = [min(p[i] for p in pts) for i in (0, 1)]
    hi = [max(p[i] for p in pts) for i in (0, 1)]
    return [(x, y) for x in range(lo[0], hi[0] + 1) for y in range(lo[1], hi[1] + 1)
            if all(cross(hull[i], hull[(i + 1) % len(hull)], (x, y)) >= 0 for i in range(len(hull)))]


def omega_data(r, T1V, T2V, xr, yr):
    """the set of the lattice points of the convex hull of T_1 x {-1}, xr x yr x {0, ..., r - 2} and T_2 x {r - 1}, with
    T_1, T_2 the lattice points of the polygons with the vertices T1V, T2V, and the numbers that Remark 7.6 uses"""
    T1 = [(x, y, -1) for (x, y) in polygon_points(T1V)]
    T2 = [(x, y, r - 1) for (x, y) in polygon_points(T2V)]
    box = [(x, y, z) for x in range(xr[0], xr[1] + 1) for y in range(yr[0], yr[1] + 1) for z in range(r - 1)]
    V = ([(x, y, -1) for (x, y) in T1V] + [(a, b, c) for a in xr for b in yr for c in (0, r - 2)]
         + [(x, y, r - 1) for (x, y) in T2V])
    S = hull_points(V)
    d = omega_core(r, S)
    d["pieces"] = (len(T1), len(box), len(T2))
    d["union"] = len(S) == len(set(S)) and set(S) == set(T1) | set(box) | set(T2)
    d["v"] = (0, 0, r - 1)
    d["vpts"] = sorted(p for p in S if tuple(x % r for x in p) == d["v"])
    d["refl"] = {u: (tuple((2 * u[i] - d["v"][i]) % r for i in range(3)) in d["occ"]) for u in d["holes"]}
    return d


def omega_core(r, S):
    """the numbers of Remark 7.6 for a finite set S of lattice points and the modulus r"""
    d = {"r": r, "S": S}
    occ = classes(S, r)
    holes = sorted(set(product(range(r), repeat=3)) - occ)
    d["holes"], d["occ"], d["Nr"], d["N2r"] = holes, occ, N(S, r), N(S, 2 * r)
    par = {}
    for p in S:
        par.setdefault(tuple(x % r for x in p), set()).add(tuple(x % 2 for x in p))
    d["heavy"] = sorted(v for v in par if len(par[v]) >= 5)
    d["par"] = par
    G = list(product(range(r), repeat=3))
    diffs = {tuple((a[i] - b[i]) % r for i in range(3)) for a in holes for b in holes}
    K = {(0, 0, 0)}
    while True:
        bigger = K | {tuple((x[i] + e[i]) % r for i in range(3)) for x in K for e in diffs}
        if bigger == K:
            break
        K = bigger
    d["K"] = K
    # the image in Q = G / K of a class: the smallest element of its coset
    rep = {}
    for w in G:
        if w not in rep:
            cos = [tuple((w[i] + e[i]) % r for i in range(3)) for e in K]
            m = min(cos)
            for c in cos:
                rep[c] = m
    image = lambda x: rep[tuple(c % r for c in x)]
    d["image"] = image
    d["Q"] = sorted(set(rep.values()))

    def order(c):
        m = 1
        while image(tuple(m * c[i] for i in range(3))) != image((0, 0, 0)):
            m += 1
        return m
    d["orders"] = sorted({order(c) for c in d["Q"]})
    hc = image(holes[0]) if holes else None
    d["hole_coset"] = hc
    coset = [w for w in G if image(w) == hc]
    d["n0"] = len([w for w in coset if w in occ])
    d["coset_occ"] = sorted(w for w in coset if w in occ)
    lab = {}
    for p in S:
        lab.setdefault(tuple(x % 2 for x in p), set()).add(tuple(x % r for x in p))
    piorder = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    d["sizes"] = [len([w for w in lab.get(pi, set()) if image(w) == hc]) for pi in piorder]
    u0 = holes[0] if holes else (0, 0, 0)
    zero = image((0, 0, 0))
    neg = lambda c: image(tuple(-x for x in c))
    I = 0
    per = []
    for pi in piorder:
        cs = {image(tuple(w[i] - u0[i] for i in range(3))) for w in lab.get(pi, set())}
        per.append(len({frozenset([c, neg(c)]) for c in cs if c != zero and neg(c) in cs}))
        I += per[-1]
    d["per"] = per
    d["I"] = I
    return d


def omega_report(name, d):
    print("    %s: %d lattice points, N_r = %d, N_2r = %d, holes %s, n_0 = %d, |Lambda_pi(0)| %s, I = %d" % (
        name, len(d["S"]), d["Nr"], d["N2r"], d["holes"], d["n0"], d["sizes"], d["I"]))


def omega_common_checks(name, d, holes_xy, vpts, n0_classes, pieces, nvals):
    """the check lines that the sets Omega_2, Omega_3, Omega_4 share: K is spanned by the class of (1, 0, 0)"""
    r = d["r"]
    a, b, c = d["pieces"]
    check("Remark 7.6, %s: the lattice points of the hull are exactly the points of the three sets, %d + %d + %d = %d"
          % (name, a, b, c, len(d["S"])), d["union"] and a + b + c == len(d["S"]) and (a, b, c) == pieces)
    check("Remark 7.6, %s: N_%d = %d and N_%d = %d <= %d = 4 N_%d" % (name, r, d["Nr"], 2 * r, d["N2r"], 4 * d["Nr"], r),
          d["N2r"] <= 4 * d["Nr"] and (d["Nr"], d["N2r"]) == nvals)
    expected_holes = sorted((x % r, y % r, r - 1) for (x, y) in holes_xy)
    check("Remark 7.6, %s: exactly %d classes are missed, those of %s, so mu = %d" % (
        name, len(holes_xy), ", ".join("(%d, %d, -1)" % h for h in holes_xy), len(holes_xy)), d["holes"] == expected_holes)
    v = d["v"]
    check("Remark 7.6, %s: exactly one class is heavy, the class v of (0, 0, -1), with the points %s in five classes "
          "modulo 2" % (name, ", ".join("(%d, %d, %d)" % p for p in vpts)),
          d["heavy"] == [v] and d["vpts"] == sorted(vpts) and len(d["par"][v]) == 5)
    Kexp = {(t % r, 0, 0) for t in range(r)}
    check("Remark 7.6, %s: K is the group of the multiples of the class of (1, 0, 0), of order %d, the heavy class lies "
          "in the coset of the holes, and Q has %d elements, of the orders %s, so it is not cyclic" % (
              name, r, len(d["Q"]), ", ".join(map(str, d["orders"]))),
          d["K"] == Kexp and d["image"](v) == d["hole_coset"] and len(d["Q"]) == r * r and max(d["orders"]) < r * r)
    expected_occ = sorted((x % r, y % r, r - 1) for (x, y) in n0_classes)
    check("Remark 7.6, %s: n_0 = %d, the occupied classes of the coset being those of %s" % (
        name, len(n0_classes), ", ".join("(%d, %d, -1)" % p for p in n0_classes)),
          d["n0"] == len(n0_classes) and d["coset_occ"] == expected_occ)


def collinear_in_Q(triple, img, r):
    """for three points b_1, b_2, b_3 of Z^3: some ordering of their images P_1, P_2, P_3 in Q has P_3 - P_1 = lambda (P_2 - P_1)
    for a residue lambda modulo r. img maps an integer vector to its image in Q and is additive"""
    for p1, p2, p3 in permutations(triple):
        d2 = tuple(p2[i] - p1[i] for i in range(3))
        d3 = tuple(p3[i] - p1[i] for i in range(3))
        if any(img(d3) == img(tuple(lam * x for x in d2)) for lam in range(r)):
            return True
    return False


def five_points_line_check(name, r, vpts, base, img, triple):
    """the line for the use of Lemma 2.12 in Proposition 7.5"""
    bs = sorted(tuple((p[i] - base[i]) // r for i in range(3)) for p in vpts)
    ims = [img(b) for b in bs]
    lines = [t for t in combinations(bs, 3) if collinear_in_Q(t, img, r)]
    check("Remark 7.6, %s: the heavy class has exactly five points in the set, the five points b = (x - (%d, %d, %d)) / %d, "
          "which are %s, have five pairwise different images in Q, and three of these images lie on a line of Q: those of %s "
          "(%s)" % (name, base[0], base[1], base[2], r, ", ".join("(%d, %d, %d)" % b for b in bs),
                    ", ".join("(%d, %d, %d)" % b for b in triple),
                    "the only such triple" if len(lines) == 1 else "one of %d such triples" % len(lines)),
          len(vpts) == 5 and all(all((p[i] - base[i]) % r == 0 for i in range(3)) for p in vpts) and len(set(ims)) == 5
          and tuple(sorted(triple)) in [tuple(sorted(t)) for t in lines])


def part2_omega_2():
    """Remark 7.6: the set Omega_2 for r = 5, from its definition"""
    d = omega_data(5, [(0, 0), (15, 10), (-5, -5)], [(0, 0), (0, 5), (-14, 2), (14, 2)], (-15, 16), (-6, 11))
    omega_report("Omega_2", d)
    if not d["holes"]:
        check("Remark 7.6, Omega_2: some class modulo 5 is missed", False)
    omega_common_checks("Omega_2", d, [(2, 0), (4, 0)], [(-5, -5, -1), (0, 0, -1), (15, 10, -1), (0, 0, 4), (0, 5, 4)],
                        [(0, 0), (1, 0), (3, 0)], (21, 2304, 74), (123, 462))
    sz = d["sizes"]
    check("Remark 7.6, Omega_2: the numbers |Lambda_pi(0)| for pi = 000, ..., 111 are %s, exactly one of them is "
          "(n_0 + 1) / 2 = 2, their sum is %d, and I = %d" % (", ".join(map(str, sz)), sum(sz), d["I"]),
          sz == [1, 1, 1, 1, 0, 2, 0, 1] and sz.count((d["n0"] + 1) // 2) == 1 and sum(sz) == 7 and d["I"] == 7)
    check("Remark 7.6, Omega_2: for the hole of (4, 0, -1) the class 2 u - v is occupied, for the hole of (2, 0, -1) it "
          "is missed", d["refl"] == {(4, 0, 4): True, (2, 0, 4): False})
    five_points_line_check("Omega_2", 5, d["vpts"], (0, 0, -1), d["image"], [(-1, -1, 0), (0, 0, 0), (3, 2, 0)])


def part2_omega_3():
    """Remark 7.6: the set Omega_3 for r = 11, from its definition"""
    d = omega_data(11, [(0, 0), (33, 22), (-11, -11)], [(-1, 0), (0, 0), (0, 11), (-47, 5), (47, 5)], (-48, 48), (-12, 23))
    omega_report("Omega_3", d)
    if not d["holes"]:
        check("Remark 7.6, Omega_3: some class modulo 11 is missed", False)
    omega_common_checks("Omega_3", d, [(4, 0), (5, 0), (8, 0), (9, 0)],
                        [(-11, -11, -1), (0, 0, -1), (33, 22, -1), (0, 0, 10), (0, 11, 10)],
                        sorted(set((x, 0) for x in range(11)) - {(4, 0), (5, 0), (8, 0), (9, 0)}), (78, 34920, 523),
                        (1327, 5132))
    sz = d["sizes"]
    check("Remark 7.6, Omega_3: the numbers |Lambda_pi(0)| for pi = 000, ..., 111 are %s, each at most "
          "(n_0 - 1) / 2 = 3, their sum is %d, and I = %d" % (", ".join(map(str, sz)), sum(sz), d["I"]),
          sz == [1, 2, 1, 1, 1, 3, 0, 2] and max(sz) <= (d["n0"] - 1) // 2 == 3 and sum(sz) == 11 and d["I"] == 20)
    check("Remark 7.6, Omega_3: the class 2 u - v is occupied for the holes of (5, 0, -1) and (9, 0, -1) and missed for "
          "those of (4, 0, -1) and (8, 0, -1)",
          d["refl"] == {(5, 0, 10): True, (9, 0, 10): True, (4, 0, 10): False, (8, 0, 10): False})
    five_points_line_check("Omega_3", 11, d["vpts"], (0, 0, -1), d["image"], [(-1, -1, 0), (0, 0, 0), (3, 2, 0)])


def part2_omega_4():
    """Remark 7.6: the set Omega_4 for r = 9, from its definition"""
    d = omega_data(9, [(0, 0), (27, 18), (-9, -9)], [(0, 0), (0, 9), (-34, 4), (34, 4)], (-35, 35), (-10, 19))
    omega_report("Omega_4", d)
    if not d["holes"]:
        check("Remark 7.6, Omega_4: some class modulo 9 is missed", False)
    omega_common_checks("Omega_4", d, [(4, 0), (7, 0), (8, 0)], [(-9, -9, -1), (0, 0, -1), (27, 18, -1), (0, 0, 8), (0, 9, 8)],
                        sorted(set((x, 0) for x in range(9)) - {(4, 0), (7, 0), (8, 0)}), (55, 17040, 310), (726, 2787))
    sz = d["sizes"]
    mu = len(d["holes"])
    check("Remark 7.6, Omega_4: the numbers |Lambda_pi(0)| for pi = 000, ..., 111 are %s, I = %d, and "
          "N_18 = %d <= 4 N_9 + (2 - I / 2) mu = %s = 2887.5" % (", ".join(map(str, sz)), d["I"], d["N2r"],
                                                                  frac_text(4 * d["Nr"] + (2 - Fraction(d["I"], 2)) * mu)),
          sz == [1, 2, 1, 1, 0, 3, 0, 2] and d["I"] == 15 and d["N2r"] <= 4 * d["Nr"] + (2 - Fraction(d["I"], 2)) * mu
          and 4 * d["Nr"] + (2 - Fraction(d["I"], 2)) * mu == Fraction(5775, 2))
    base = (-9, -9, -1)
    bs = sorted(tuple((p[i] - base[i]) // 9 for i in range(3)) for p in d["vpts"])
    img = d["image"]
    same3 = [(a, b) for a, b in combinations(bs, 2) if img(tuple(3 * x for x in a)) == img(tuple(3 * x for x in b))]
    diff = (0, 0, 0)
    if same3:
        a, b = same3[0]
        diff = tuple(a[i] - b[i] for i in range(3))
    ord_diff = next(m for m in range(1, 82) if img(tuple(m * x for x in diff)) == img((0, 0, 0)))
    check("Remark 7.6, Omega_4: the five points b = (x - (-9, -9, -1)) / 9 of the heavy class are (0, 0, 0), (1, 1, 0), "
          "(1, 1, 1), (1, 2, 1), (4, 3, 0), their images in Q are pairwise different, exactly one pair of them, (0, 0, 0) and "
          "(4, 3, 0), has the same image after multiplication by 3, and the difference of the images of these two has the "
          "order 3",
          bs == sorted([(0, 0, 0), (1, 1, 0), (1, 1, 1), (1, 2, 1), (4, 3, 0)]) and len({img(b) for b in bs}) == 5
          and same3 == [((0, 0, 0), (4, 3, 0))] and ord_diff == 3)
    t = 3
    zero = img((0, 0, 0))
    tQ = sorted({img(tuple(t * x for x in w)) for w in product(range(9), repeat=3)})

    def sum_img(vs):
        return img(tuple(sum(v[i] for v in vs) for i in range(3)))
    # in tQ, three different elements lie on a line exactly when their sum is 0
    def on_line(a, b, c):
        return any(img(tuple(c[i] - a[i] for i in range(3))) == img(tuple(lam * (b[i] - a[i]) for i in range(3)))
                   for lam in range(9))
    tq_ok = len(tQ) == 9 and all(on_line(a, b, c) == (sum_img([a, b, c]) == zero) for a, b, c in combinations(tQ, 3))
    ok_case = len(same3) == 1
    which = set()
    if same3:
        bi, bj = same3[0]
        for origin, other in ((bj, bi), (bi, bj)):
            sv = tuple(other[i] - origin[i] for i in range(3))
            s_, minus_s = img(sv), img(tuple(-x for x in sv))
            rest = [b for b in bs if b not in (bi, bj)]
            tys = [tuple(t * (b[i] - origin[i]) for i in range(3)) for b in rest]
            four = [(0, 0, 0)] + tys
            ok_case = ok_case and len({img(x) for x in four}) == 4
            ok_case = ok_case and all(sum_img(list(c3)) != zero for c3 in combinations(four, 3))
            hits = [b for b, ty in zip(rest, tys) if img(ty) in (s_, minus_s)]
            ok_case = ok_case and len(hits) >= 1
            which |= set(hits)
    check("Remark 7.6, Omega_4, the remaining case: with t = 3 and the pair (0, 0, 0), (4, 3, 0) of the five images, "
          "s their difference and y, z, w the other three images minus the origin, the four elements 0, t y, t z, t w of Q are "
          "pairwise different, no three of them have the sum 0, and one of t y, t z, t w is s or -s, namely the one of %s, for "
          "both choices of the origin (in tQ, of order 9, three different elements lie on a line exactly when their sum is 0)" % (
              ", ".join("(%d, %d, %d)" % b for b in sorted(which))),
          ok_case and tq_ok and sorted(which) == [(1, 1, 0)] and same3 == [((0, 0, 0), (4, 3, 0))])
    check("Remark 7.6, Omega_4: the class 2 u - v is occupied for exactly one hole, that of (7, 0, -1)",
          [u for u, o in d["refl"].items() if o] == [(7, 0, 8)])


def part2_omega_5():
    """Remark 7.6: the set Omega_5 for r = 21, from its definition: the x in Z^3 with 8 x - (1, -4, -2) in 48 conv(P)"""
    r = 21
    Pv = [(4, 0, 0), (-4, 0, 0), (0, 5, 0), (0, -5, 0), (0, 0, 3), (0, 0, -3), (0, -4, -2), (-2, 3, -3), (-1, 3, 2), (-2, 3, 4)]
    c = (1, -4, -2)
    # a . y <= b on 48 conv(P) with y = 8 x - c becomes (8 a) . x <= b + a . c
    ineqs = [(tuple(8 * a[i] for i in range(3)), b + sum(a[i] * c[i] for i in range(3)))
             for (a, b) in facets([tuple(48 * t for t in p) for p in Pv])]
    lo = [-((-(c[i] + 48 * min(p[i] for p in Pv))) // 8) for i in range(3)]
    hi = [(c[i] + 48 * max(p[i] for p in Pv)) // 8 for i in range(3)]
    S = points_ineq(ineqs, lo, hi)
    d = omega_core(r, S)
    omega_report("Omega_5", d)
    if not d["holes"]:
        check("Remark 7.6, Omega_5: some class modulo 21 is missed", False)
    img = d["image"]
    check("Remark 7.6, Omega_5: the set has %d points, N_21 = %d and N_42 = %d <= %d = 4 N_21" % (
        len(S), d["Nr"], d["N2r"], 4 * d["Nr"]),
          (len(S), d["Nr"], d["N2r"]) == (27440, 9259, 26413) and d["N2r"] <= 4 * d["Nr"])
    check("Remark 7.6, Omega_5: exactly two classes are missed, those of (6, 13, 9) and (9, 18, 10), so mu = 2",
          d["holes"] == [(6, 13, 9), (9, 18, 10)])
    check("Remark 7.6, Omega_5: K is the group of the multiples of the class of (3, 5, 1), of order 21, and Q has %d "
          "elements of the orders %s, so it is not cyclic" % (len(d["Q"]), ", ".join(map(str, d["orders"]))),
          d["K"] == {tuple((t * g) % r for g in (3, 5, 1)) for t in range(r)} and len(d["K"]) == 21 and len(d["Q"]) == 441
          and d["orders"] == [1, 3, 7, 21])
    v = (9, 11, 17)
    heavy = d["heavy"]
    vpts = sorted(p for p in S if tuple(x % r for x in p) == v)
    expected_v = sorted([(-12, -10, -4), (-12, 11, -4), (-12, 11, 17), (9, -10, -4), (9, 11, -4)])
    # the points lie in one class modulo 21, so their differences are 21 times integer vectors: these must be primitive
    prim = all(all((a[i] - b[i]) % r == 0 for i in range(3))
               and gcd(gcd(abs(a[0] - b[0]) // r, abs(a[1] - b[1]) // r), abs(a[2] - b[2]) // r) == 1
               for a, b in combinations(vpts, 2))
    check("Remark 7.6, Omega_5: n_0 = %d. There are %d heavy classes, each meets exactly five classes modulo 2, and "
          "exactly one of them lies in the coset of the missed classes, the class of (9, 11, 17), whose points (-12, -10, -4), "
          "(-12, 11, -4), (-12, 11, 17), (9, -10, -4), (9, 11, -4) lie in five classes modulo 2, and their pairwise "
          "differences are 21 times primitive vectors" % (d["n0"], len(heavy)),
          d["n0"] == 19 and len(heavy) == 176 and all(len(d["par"][h]) == 5 for h in heavy)
          and [h for h in heavy if img(h) == d["hole_coset"]] == [v] and vpts == expected_v and len(d["par"][v]) == 5 and prim)
    sz = d["sizes"]
    mu = len(d["holes"])
    bound = 4 * d["Nr"] + (2 - Fraction(d["I"], 2)) * mu
    check("Remark 7.6, Omega_5: the numbers |Lambda_pi(0)| for pi = 000, ..., 111 are %s, I = %d, which is %s for the "
          "classes pi, and N_42 = %d <= 4 N_21 + (2 - I / 2) mu = %s" % (
              ", ".join(map(str, sz)), d["I"], ", ".join(map(str, d["per"])), d["N2r"], frac_text(bound)),
          sz == [5, 7, 8, 8, 9, 8, 7, 5] and d["I"] == 1760 and d["per"] == [220] * 8 and bound == 35280
          and d["N2r"] <= bound)
    base = (-12, -10, -4)
    bs = sorted(tuple((p[i] - base[i]) // r for i in range(3)) for p in vpts)
    im = [img(b) for b in bs]
    im7 = [img(tuple(7 * x for x in b)) for b in bs]
    trio = [(0, 0, 0), (0, 1, 0), (0, 1, 1)]
    s7 = img(tuple(7 * sum(b[i] for b in trio) for i in range(3)))
    check("Remark 7.6, Omega_5: the five points b = (x - (-12, -10, -4)) / 21 are (0, 0, 0), (0, 1, 0), (0, 1, 1), "
          "(1, 0, 0), (1, 1, 0), with pairwise primitive differences, their images in Q are pairwise different, so are their "
          "multiples by 7, and the multiples by 7 of the images of (0, 0, 0), (0, 1, 0), (0, 1, 1) have the sum 0",
          bs == sorted([(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 0)]) and len(set(im)) == 5 and len(set(im7)) == 5
          and s7 == img((0, 0, 0))
          and all(gcd(gcd(abs(a[0] - b[0]), abs(a[1] - b[1])), abs(a[2] - b[2])) == 1 for a, b in combinations(bs, 2)))
    check("Remark 7.6, Omega_5: for each of the two missed classes u and every heavy class x the class 2 u - x is "
          "occupied",
          all(tuple((2 * u[i] - x[i]) % r for i in range(3)) in d["occ"] for u in d["holes"] for x in heavy))


def part2_omega_6():
    """Remark 7.6: the set Omega_6 for r = 15, from its definition"""
    d = omega_data(15, [(0, 0), (90, -165), (15, -30)], [(0, 0), (0, 15), (6, 15), (-79, 7), (79, 7)], (-80, 91), (-166, 16))
    omega_report("Omega_6", d)
    if not d["holes"]:
        check("Remark 7.6, Omega_6: some class modulo 15 is missed", False)
    omega_common_checks("Omega_6", d, [(7, 0), (11, 0), (13, 0), (14, 0)],
                        [(0, 0, -1), (15, -30, -1), (90, -165, -1), (0, 0, 14), (0, 15, 14)],
                        sorted(set((x, 0) for x in range(15)) - {(7, 0), (11, 0), (13, 0), (14, 0)}), (136, 440664, 1215),
                        (3371, 13152))
    r = 15
    v = d["v"]
    refl = {u[0]: tuple((2 * u[i] - v[i]) % r for i in range(3)) for u in d["holes"]}
    check("Remark 7.6, Omega_6: for each missed class u the class 2 u - v is missed, t = 7, 11, 13, 14 going to "
          "t = 14, 7, 11, 13",
          refl == {7: (14, 0, 14), 11: (7, 0, 14), 13: (11, 0, 14), 14: (13, 0, 14)}
          and all(w not in d["occ"] for w in refl.values()))
    sz = d["sizes"]
    mu = len(d["holes"])
    bound = 4 * d["Nr"] + (2 - Fraction(d["I"], 2)) * mu
    check("Remark 7.6, Omega_6: the numbers |Lambda_pi(0)| for pi = 000, ..., 111 are %s, I = %d, and N_30 = %d <= "
          "4 N_15 + (2 - I / 2) mu = %s" % (", ".join(map(str, sz)), d["I"], d["N2r"], frac_text(bound)),
          sz == [1, 3, 4, 4, 0, 3, 3, 1] and d["I"] == 28 and bound == 13436 and d["N2r"] <= bound)
    base = (0, 0, -1)
    bs = sorted(tuple((p[i] - base[i]) // r for i in range(3)) for p in d["vpts"])
    img = d["image"]
    same5 = [(a, b) for a, b in combinations(bs, 2) if img(tuple(5 * x for x in a)) == img(tuple(5 * x for x in b))]
    diff = (0, 0, 0)
    if same5:
        a, b = same5[0]
        diff = tuple(a[i] - b[i] for i in range(3))
    ord_diff = next(m for m in range(1, 226) if img(tuple(m * x for x in diff)) == img((0, 0, 0)))
    check("Remark 7.6, Omega_6: the five points b = (x - (0, 0, -1)) / 15 are (0, 0, 0), (0, 0, 1), (0, 1, 1), "
          "(1, -2, 0), (6, -11, 0), their images in Q are pairwise different, exactly one pair of them, (1, -2, 0) and "
          "(6, -11, 0), has the same image after multiplication by 5, and the difference of the images of these two has the "
          "order 5",
          bs == sorted([(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, -2, 0), (6, -11, 0)]) and len({img(b) for b in bs}) == 5
          and same5 == [((1, -2, 0), (6, -11, 0))] and ord_diff == 5)


def part2():
    print("PART 2.  The finite facts quoted in Section 8")
    part2_modulus_three()
    print("  the sets of Remark 7.6")
    part2_odd_example()
    part2_heavy_family()
    part2_omega_1()
    part2_omega_2()
    part2_omega_3()
    part2_omega_4()
    part2_omega_5()
    part2_omega_6()
    print()


# ------------------------------------------------------------------------------------------------------------------
# Part 3.  The closures of Section 12.  Every generator is one entry of the list FAMILIES:
# (name, description, predicate on (r, s), kind).  The families of kind "base" generate the base set B.  They follow
# easily from statements that were public before the first version of this paper, and a base family is added by one more entry of this
# kind.  B+ is generated by
# the families of the kinds "base" and "on".  A family of kind "off" is a consequence of an inequality that is not
# proved here, and it is used only for the conditional counts.  The pairs that the paper obtains are those of B+
# minus B, also when one of its theorems gives a pair of B as well.
# Rules:  composition, (r, t) and (t, s) give (r, s).   multiples, (r, s) gives (k r, k s).   Always 2 <= r < s.
# The predicates of the families of B are those of the computation of the base set that accompanies its
# description, with the same names and in the same order.
# ------------------------------------------------------------------------------------------------------------------
def is_power_of_two(r):
    return r >= 1 and r & (r - 1) == 0


def is_power_of(r, p):
    """r = p^k with k >= 1"""
    if r < p:
        return False
    while r % p == 0:
        r //= p
    return r == 1


def chain(r, s, p, every=False):
    """r = p^k with k >= 1 (or any r if every is True), and there is i >= 1 with s <= p^i r and p^(2 i) r^3 <= s^3.
    The least i with s <= p^i r is tested, since a larger i makes the second condition stronger."""
    if s <= r or not (every or is_power_of(r, p)):
        return False
    i = 1
    while p ** i * r < s:
        i += 1
    return s ** 3 >= p ** (2 * i) * r ** 3


def mult_order(a, p):
    k, x = 1, a % p
    while x != 1:
        x, k = x * a % p, k + 1
    return k


def from_three(r, s):
    """r = 3 * 2^k with k >= 0, s <= 2 r and 7 s^3 >= 32 r^3"""
    return r % 3 == 0 and is_power_of_two(r // 3) and r < s <= 2 * r and 7 * s ** 3 >= 32 * r ** 3


def every_multiplier(r, s):
    """there is j >= 2 with s <= j r and s^3 >= j^2 r^3"""
    return any(s <= j * r and s ** 3 >= j * j * r ** 3 for j in range(2, s + 1))


def part_a(r, s):
    """the pairs of Theorem 1.5(a), by the equivalent description of that part"""
    return 4 * r ** 3 <= s ** 3 <= 8 * r ** 3 or s ** 3 >= 9 * r ** 3


def part_b(r, s):
    """the pairs of Theorem 1.5(b): r (s - r) >= 3 (r + s - gcd(r, s))"""
    return r * (s - r) >= 3 * (r + s - gcd(r, s))


def pair_of_theorem(r, s):
    return part_a(r, s) or part_b(r, s)


FAMILIES = [
    ("mult", "Lemma 2.3(a)  s is a multiple of r", lambda r, s: s % r == 0, "base"),
    ("Aqu", "[Aqu]  the pair (2, 3)", lambda r, s: (r, s) == (2, 3), "base"),
    ("AquC", "[AquC]  the pair (3, 4)", lambda r, s: (r, s) == (3, 4), "base"),
    ("pow2", "[AquC, Remark 4.2] and Lemma 5.1  r a power of two, s <= 2^i r and 4^i r^3 <= s^3 for some i >= 1",
     lambda r, s: chain(r, s, 2), "base"),
    ("pow3", "Corollary 3.9 with p = 3  r a power of three, s <= 3^i r and 9^i r^3 <= s^3 for some i >= 1",
     lambda r, s: chain(r, s, 3), "base"),
    ("cap7", "Proposition 2.20  s <= 2 r and s^3 >= 7 r^3", lambda r, s: s <= 2 * r and s ** 3 >= 7 * r ** 3, "base"),
    ("b327", "Proposition 12.4 and Lemma 5.1  r = 3 * 2^k with k >= 0, s <= 2 r and 7 s^3 >= 32 r^3",
     from_three, "base"),
    ("caps", "Proposition 2.20  s^3 >= 13 r^3 (the caps 13 and floor(3 j^2 / 2))",
     lambda r, s: s ** 3 >= 13 * r ** 3, "base"),
    ("TA", "Theorem 1.5(a), from Theorem 1.1  s <= j r and s^3 >= j^2 r^3 for some j >= 2", every_multiplier,
     "on"),
    ("TB", "Theorem 1.5(b), Section 13  r (s - r) >= 3 (r + s - gcd(r, s))", part_b, "on"),
]
BASE = tuple(name for (name, desc, pred, kind) in FAMILIES if kind == "base")
PRED = {name: pred for (name, desc, pred, kind) in FAMILIES}
BPLUS = tuple(name for (name, desc, pred, kind) in FAMILIES if kind in ("base", "on"))
OFF = tuple(name for (name, desc, pred, kind) in FAMILIES if kind == "off")


def generators(S, names):
    return {(r, s) for s in range(3, S + 1) for r in range(2, s) if any(PRED[n](r, s) for n in names)}


def closure_fixed_point(S, gen):
    """repeat the two rules until nothing changes"""
    known = set(gen)
    changed = True
    while changed:
        changed = False
        for (r, s) in sorted(known):
            k = 2
            while k * s <= S:
                if (k * r, k * s) not in known:
                    known.add((k * r, k * s))
                    changed = True
                k += 1
        after = {}
        for (r, s) in known:
            after.setdefault(r, set()).add(s)
        for (r, t) in sorted(known):
            for s in after.get(t, ()):
                if (r, s) not in known:
                    known.add((r, s))
                    changed = True
    return known


def closure_single_pass(S, gen):
    """one pass in the order of increasing s and, for equal s, decreasing r"""
    known = set()
    for s in range(3, S + 1):
        for r in range(s - 1, 1, -1):
            ok = (r, s) in gen
            if not ok:
                g = gcd(r, s)
                ok = any(g % k == 0 and (r // k, s // k) in known for k in range(2, g + 1))
            if not ok:
                ok = any((r, m) in known and (m, s) in known for m in range(r + 1, s))
            if ok:
                known.add((r, s))
    return known


def closure(S, names, label=None):
    gen = generators(S, names)
    a = closure_fixed_point(S, gen)
    b = closure_single_pass(S, gen)
    if label is not None:
        check("s <= %d, %s: the two computations of the closure agree" % (S, label), a == b)
    elif a != b:
        check("s <= %d: the two computations of the closure agree" % S, False)
    return a


EXPECT = {'B': (219, 859), 'Bwithout': {'mult': (219, 859), 'Aqu': (207, 836), 'AquC': (209, 833), 'pow2': (208, 830),
          'pow3': (218, 854), 'cap7': (216, 835), 'b327': (211, 839), 'caps': (183, 635)}, 'B+': (288, 1418), 'new30':
          [(5, 8), (5, 9), (5, 11), (7, 12), (7, 13), (7, 15), (7, 16), (8, 17), (9, 17), (10, 16), (10, 17), (10,
          18), (10, 19), (10, 21), (10, 22), (10, 23), (11, 18), (11, 19), (11, 20), (11, 21), (11, 23), (11, 24),
          (11, 25), (12, 25), (13, 21), (13, 22), (13, 23), (13, 24), (13, 27), (13, 28), (13, 29), (13, 30), (14,
          22), (14, 23), (14, 24), (14, 25), (14, 26), (14, 29), (14, 30), (15, 23), (15, 24), (15, 26), (15, 27),
          (15, 28), (16, 25), (17, 25), (17, 26), (17, 27), (17, 28), (17, 29), (17, 30), (18, 25), (18, 26), (18,
          28), (18, 29), (19, 26), (19, 27), (19, 28), (19, 29), (19, 30), (20, 27), (20, 28), (20, 29), (21, 29),
          (21, 30), (22, 29), (22, 30), (23, 30), (24, 30)], 'new60': 559, 'nota30': [(13, 27), (14, 22), (14, 29),
          (15, 23), (16, 25), (17, 25), (17, 26), (18, 25), (18, 26), (18, 28), (19, 26), (19, 27), (19, 28), (19,
          29), (19, 30), (20, 27), (20, 28), (20, 29), (21, 29), (21, 30), (22, 29), (22, 30), (23, 30), (24, 30)],
          'dim4': [(5, 8), (5, 9), (7, 12), (7, 13), (9, 17), (10, 16), (10, 17), (10, 18), (10, 19), (11, 18), (11,
          19), (11, 20), (11, 21), (13, 21), (13, 22), (13, 23), (13, 24), (14, 22), (14, 23), (14, 24), (14, 25),
          (14, 26), (15, 23), (15, 24), (15, 26), (15, 27), (15, 28), (16, 25), (17, 25), (17, 26), (17, 27), (17,
          28), (17, 29), (17, 30), (18, 25), (18, 26), (18, 28), (18, 29), (19, 26), (19, 27), (19, 28), (19, 29),
          (19, 30), (20, 27), (20, 28), (20, 29), (21, 29), (21, 30), (22, 29), (22, 30), (23, 30), (24, 30)],
          'dim4small': 22, 'gap7': [(12, 19), (13, 20), (15, 22), (16, 23), (17, 24)], 'rows': {4: [5], 5: [6, 7], 6:
          [7], 7: [8, 9, 10, 11], 8: [9, 10, 11], 9: [10, 11, 13, 14], 10: [11, 12, 13, 14], 11: [12, 13, 14, 15, 16,
          17], 12: [13, 14, 15, 17, 19]}, 'q12': [13, 14, 17, 19], 'q8': [9, 11]}


def part3():
    print("PART 3.  The closures of Section 12")
    print("  the families of generators (name, kind, description)")
    for (name, desc, pred, kind) in FAMILIES:
        print("    %-5s %-4s %s" % (name, kind, desc))
    print("  B is generated by %s, B+ by %s" % (" ".join(BASE), " ".join(BPLUS)))
    B, P = {}, {}
    for S in (30, 60):
        total = (S - 1) * (S - 2) // 2
        B[S] = closure(S, BASE, label="B")
        P[S] = closure(S, BPLUS, label="B+")
        print("  s <= %d: B %d, B+ %d, of the %d pairs" % (S, len(B[S]), len(P[S]), total))
    check("B has %d of the 406 pairs with s <= 30 and %d of the 1711 pairs with s <= 60" % EXPECT["B"],
          (len(B[30]), len(B[60])) == EXPECT["B"])
    without = {}
    for name in BASE:
        without[name] = tuple(len(closure(S, tuple(n for n in BASE if n != name))) for S in (30, 60))
        print("  B without %-4s: %d and %d" % (name, without[name][0], without[name][1]))
    check("B without one family: %s" % ", ".join("%s %d and %d" % (n, without[n][0], without[n][1]) for n in BASE),
          without == EXPECT["Bwithout"])
    check("every pair with s > 3 r and s <= 60 is in B", all((r, s) in B[60] for r in range(2, 20) for s in range(3 * r + 1, 61)))
    check("Section 12: 2 (j - 1)^3 >= 3 j^2 for 4 <= j <= 1000, and for 2 <= r < s <= 60 the pairs with s^3 >= 13 r^3 "
          "are the pairs that Lemma 2.22 gives with the caps of Proposition 2.20, that is, the pairs "
          "with s <= j r and s^3 >= floor(3 j^2 / 2) r^3 for some j >= 3",
          all(2 * (j - 1) ** 3 >= 3 * j * j for j in range(4, 1001))
          and all((s ** 3 >= 13 * r ** 3) == any(s <= j * r and s ** 3 >= (3 * j * j // 2) * r ** 3 for j in range(3, s + 1))
                  for s in range(3, 61) for r in range(2, s)))
    check("B+ has %d of 406 and %d of 1711 pairs, so %d and %d pairs are not in B+" % (
        EXPECT["B+"] + (406 - EXPECT["B+"][0], 1711 - EXPECT["B+"][1])), (len(P[30]), len(P[60])) == EXPECT["B+"])
    check("B is contained in B+", B[30] <= P[30] and B[60] <= P[60])
    new30 = sorted(P[30] - B[30])
    new60 = sorted(P[60] - B[60])
    print("  the %d pairs of B+ minus B with s <= 30: %s" % (len(new30), pairs_text(new30)))
    print("  the %d pairs of B+ minus B with 31 <= s <= 60: %s" % (
        len([p for p in new60 if p[1] > 30]), pairs_text([p for p in new60 if p[1] > 30])))
    check("the %d pairs of B+ minus B with s <= 30, and %d with s <= 60" % (len(EXPECT["new30"]), EXPECT["new60"]),
          new30 == EXPECT["new30"] and len(new60) == EXPECT["new60"])
    check("Section 12: each of the %d pairs of B+ minus B with s <= 30 is itself a pair of Theorem 1.5, "
          "of part (a) or of part (b)" % len(new30), all(pair_of_theorem(r, s) for (r, s) in new30))
    nota = [p for p in new30 if not part_a(*p)]
    print("  the %d pairs of B+ minus B with s <= 30 that are not pairs of part (a): %s" % (len(nota), pairs_text(nota)))
    check("the %d pairs of B+ minus B with s <= 30 that are not pairs of Theorem 1.5(a) are %s" % (
        len(EXPECT["nota30"]), pairs_text(EXPECT["nota30"])), nota == EXPECT["nota30"] and all(part_b(*p) for p in nota))
    check("each of the %d pairs of B+ minus B with s <= 60 is itself a pair of Theorem 1.5 as well" % len(new60),
          all(pair_of_theorem(r, s) for (r, s) in new60))
    dim4 = [p for p in new30 if p[1] < 2 * p[0]]
    inprint = [p for p in dim4 if p[0] <= 3 or 3 * p[1] == 5 * p[0]]
    small = [p for p in dim4 if p[1] ** 3 < 4 * p[0] ** 3]
    print("  the %d pairs (q_4, q_3) of B+ minus B with q_3 <= 30 and q_4 < q_3 < 2 q_4: %s" % (len(dim4), pairs_text(dim4)))
    print("  of these, with q_3^3 < 4 q_4^3: %s" % pairs_text(small))
    check("the %d pairs (q_4, q_3) of B+ minus B with q_3 <= 30 and q_4 < q_3 < 2 q_4 are %s, each of them a pair of "
          "Theorem 1.5" % (len(EXPECT["dim4"]), pairs_text(EXPECT["dim4"])),
          dim4 == EXPECT["dim4"] and all(pair_of_theorem(*p) for p in dim4))
    check("for %d of them q_3^3 < 4 q_4^3, and these are pairs of Theorem 1.5(b). None of the %d has q_4 <= 3 or the "
          "form (3 t, 5 t)" % (EXPECT["dim4small"], len(EXPECT["dim4"])),
          len(small) == EXPECT["dim4small"] and all(part_b(*p) for p in small) and inprint == [])
    no23 = [closure(S, tuple(n for n in BPLUS if n not in ("Aqu", "AquC"))) for S in (30, 60)]
    lost23 = [sorted(set(new30) - no23[0]), sorted(set(new60) - no23[1])]
    print("  without the pairs (2, 3) and (3, 4): %d and %d pairs, pairs of B+ minus B lost: %s and %s" % (
        len(no23[0]), len(no23[1]), pairs_text(lost23[0]), pairs_text(lost23[1])))
    check("without the pairs (2, 3) and (3, 4) as generators no pair of B+ minus B with s <= 30 or with s <= 60 is lost",
          lost23 == [[], []])
    cons = [(r, r + 1) for r in range(2, 60) if (r, r + 1) in P[60]]
    print("  pairs (r, r + 1) in B+ with s <= 60: %s" % pairs_text(cons))
    check("the only pairs (r, r + 1) in B+ with s <= 60 are (2, 3) and (3, 4)", cons == [(2, 3), (3, 4)])
    gap = {k: [(r, r + k) for r in range(2, 61 - k) if (r, r + k) not in P[60]] for k in range(6, 59)}
    print("  pairs with s - r = 7 and s <= 60 not in B+: %s" % pairs_text(gap[7]))
    print("  pairs with s - r = 6 and s <= 60 not in B+: %s" % pairs_text(gap[6]))
    check("for s <= 60 every pair with s - r >= 8 is in B+, the pairs with s - r = 7 that are not in B+ are %s, and the pairs "
          "with s - r = 6 that are not in B+ are the (r, r + 6) with r >= 11 for which 6 does not divide r" % pairs_text(EXPECT["gap7"]),
          all(gap[k] == [] for k in range(8, 59)) and gap[7] == EXPECT["gap7"]
          and gap[6] == [(r, r + 6) for r in range(11, 55) if r % 6 != 0])
    print("  pairs (r, s) with s <= 30 that are not in B+")
    rows = {}
    for r in range(2, 30):
        rows[r] = [s for s in range(r + 1, 31) if (r, s) not in P[30]]
        print("    r = %2d: %s" % (r, ranges(rows[r])))
    check("Table 4: the rows r <= 12",
          all(rows[r] == EXPECT["rows"].get(r, []) for r in range(2, 13)))
    check("%d pairs with s <= 30 are not in B+, as the lists show" % (406 - len(P[30])),
          sum(len(v) for v in rows.values()) == 406 - len(P[30]))
    print("  pairs (r, s) with 31 <= s <= 60 that are not in B+")
    for r in range(2, 60):
        miss = [s for s in range(max(r + 1, 31), 61) if (r, s) not in P[60]]
        if miss:
            print("    r = %2d: %s" % (r, ranges(miss)))
    qs = {}
    for q3, key in ((12, "q12"), (8, "q8")):
        q2 = [s for s in range(q3 + 1, 61) if (q3, s) not in P[60] and s % q3 != 0
              and not (q3 % 4 == 0 and s % (q3 // 4) == 0)]
        print("  q_3 = %d: the q_2 <= 60 with (q_3, q_2) not in B+, q_3 not dividing q_2 and q_3 not 4 t with t dividing q_2: %s" % (
            q3, q2))
        check("q_3 = %d: these q_2 are %s, and (q_3, s) is in B for every s with s^3 >= 13 q_3^3" % (q3, q2),
              q2 == EXPECT[key] and all((q3, s) in B[60] for s in range(q3 + 1, 61) if s ** 3 >= 13 * q3 ** 3))
        qs[q3] = q2
    check("after the proof of Corollary 1.6: for (q_4, q_3) = (7, 12) these are q_2 = 13, 14, 17, 19, and for "
          "(q_4, q_3) = (5, 8) they are q_2 = 9 and 11, by Table 4 (the rows 8 and 12) and because every pair "
          "(12, s) with s >= 20 and every pair (8, s) with s >= 13 is a pair of Theorem 1.5 (for s <= 1000), "
          "while (12, 19) and (8, 12) are not",
          qs[12] == [13, 14, 17, 19] and qs[8] == [9, 11]
          and [s for s in range(13, 31) if (12, s) not in P[30]] == [13, 14, 15, 17, 19]
          and [s for s in range(9, 31) if (8, s) not in P[30]] == [9, 10, 11]
          and all(pair_of_theorem(12, s) for s in range(20, 1001)) and not pair_of_theorem(12, 19)
          and all(pair_of_theorem(8, s) for s in range(13, 1001)) and not pair_of_theorem(8, 12))
    print()


# ------------------------------------------------------------------------------------------------------------------
# Lattice points of polytopes given by inequalities a . x <= b with integer a and b.  The facet inequalities of the
# convex hull of finitely many points (not all in a plane) are found from triples of the points.
# ------------------------------------------------------------------------------------------------------------------
def facets(points):
    planes = set()
    for a, b, c in combinations(points, 3):
        u = tuple(b[i] - a[i] for i in range(3))
        v = tuple(c[i] - a[i] for i in range(3))
        nrm = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
        if nrm == (0, 0, 0):
            continue
        g = gcd(gcd(abs(nrm[0]), abs(nrm[1])), abs(nrm[2]))
        nrm = tuple(x // g for x in nrm)
        d = sum(nrm[i] * a[i] for i in range(3))
        vals = [sum(nrm[i] * p[i] for i in range(3)) - d for p in points]
        if all(x <= 0 for x in vals):
            planes.add((nrm, d))
        elif all(x >= 0 for x in vals):
            planes.add((tuple(-x for x in nrm), -d))
    return sorted(planes)


def points_ineq(ineqs, lo, hi):
    """the lattice points x of the box lo <= x <= hi with a . x <= b for every (a, b) in ineqs"""
    zc = [(a, b) for (a, b) in ineqs if a[2] != 0]
    xy = [(a, b) for (a, b) in ineqs if a[2] == 0]
    out = []
    for x in range(lo[0], hi[0] + 1):
        for y in range(lo[1], hi[1] + 1):
            if any(a[0] * x + a[1] * y > b for (a, b) in xy):
                continue
            z0, z1 = lo[2], hi[2]
            for (a, b) in zc:
                rest = b - a[0] * x - a[1] * y
                if a[2] > 0:
                    z1 = min(z1, rest // a[2])
                else:
                    z0 = max(z0, ceil_div(rest, a[2]))
            for z in range(z0, z1 + 1):
                out.append((x, y, z))
    return out


def hull_points(vertices):
    lo = [min(p[i] for p in vertices) for i in range(3)]
    hi = [max(p[i] for p in vertices) for i in range(3)]
    return points_ineq(facets(vertices), lo, hi)


def det_vectors(a, b, c):
    """the determinant of the matrix with the columns a, b, c"""
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def minus(a, b):
    return tuple(a[i] - b[i] for i in range(3))


def five_dets(points):
    """for five points, the absolute values of the determinants of the tetrahedra on the four points other than the
    i-th one (the normalised volumes), in the order of the points"""
    out = []
    for i in range(5):
        q = [points[j] for j in range(5) if j != i]
        out.append(abs(det_vectors(minus(q[1], q[0]), minus(q[2], q[0]), minus(q[3], q[0]))))
    return out


def lattice_index(points):
    """the index in Z^3 of the subgroup generated by the differences of the points (0 if its rank is less than 3)"""
    d = [minus(p, points[0]) for p in points[1:]]
    g = 0
    for a, b, c in combinations(d, 3):
        g = gcd(g, abs(det_vectors(a, b, c)))
    return g


def unimodular_maps(V, W):
    """the affine maps x -> M x + t with an integer matrix M of determinant 1 or -1 that carry the four points V onto the
    four points W, found by trying the 24 assignments"""
    A = [minus(V[k], V[0]) for k in (1, 2, 3)]
    D = det_vectors(*A)
    adj = [[A[(r + 1) % 3][(c + 1) % 3] * A[(r + 2) % 3][(c + 2) % 3] - A[(r + 1) % 3][(c + 2) % 3] * A[(r + 2) % 3][(c + 1) % 3]
            for c in range(3)] for r in range(3)]
    found = []
    for perm in permutations(W):
        B = [minus(perm[k], perm[0]) for k in (1, 2, 3)]
        # M has the columns M e_c, and M A_k = B_k for k = 1, 2, 3, so M = (B) (A)^(-1) with A, B the matrices of columns
        M = [[Fraction(sum(B[k][r] * adj[k][c] for k in range(3)), D) for c in range(3)] for r in range(3)]
        if all(x.denominator == 1 for row in M for x in row):
            Mi = [[int(x) for x in row] for row in M]
            if abs(det_vectors(*[tuple(Mi[r][c] for r in range(3)) for c in range(3)])) == 1:
                t = tuple(perm[0][r] - sum(Mi[r][c] * V[0][c] for c in range(3)) for r in range(3))
                if all(tuple(sum(Mi[r][c] * V[k][c] for c in range(3)) + t[r] for r in range(3)) == perm[k] for k in range(4)):
                    found.append((Mi, t))
    return found


def classes(points, q):
    return {tuple(x % q for x in p) for p in points}


def N(points, q):
    return len(classes(points, q))


# ------------------------------------------------------------------------------------------------------------------
# Part 4.  Examples.
# ------------------------------------------------------------------------------------------------------------------
def s3r_points_W(r):
    """the lattice points of S_(3,r) from the inequalities W_i(y) >= T of [Aqu, Section 3], d = 3, n = 4, B = 3 r + 2"""
    B = 3 * r + 2
    T = 1 + r * (1 + B + B * B)
    out = []
    for y1 in range(-2, 3 * r + 3):
        for y2 in range(-2, 3 * r + 3):
            for y3 in range(-2, 3 * r + 3):
                y = (y1, y2, y3, 3 * r - y1 - y2 - y3)
                if all(B ** 3 * y[i] + B ** 2 * y[(i + 1) % 4] + B * y[(i + 2) % 4] + y[(i + 3) % 4] >= T for i in range(4)):
                    out.append(y)
    return sorted(out)


def s3r_points_lex(r):
    """the lattice points of S_(3,r) from the description quoted before Proposition 3.5"""
    out = []
    for y1 in range(3 * r + 1):
        for y2 in range(3 * r + 1 - y1):
            for y3 in range(3 * r + 1 - y1 - y2):
                y = (y1, y2, y3, 3 * r - y1 - y2 - y3)
                ok = True
                for i in range(4):
                    if y[i] == 0:
                        rest = [y[(i + k) % 4] for k in (1, 2, 3)]
                        first = [e for e in rest if e != r]
                        if not first or first[0] < r:
                            ok = False
                            break
                if ok:
                    out.append(y)
    return sorted(out)


def coset_labels(points, basis):
    """the cosets of the lattice spanned by the three integer vectors of basis that the points meet, as fractional parts"""
    e, f, g = basis
    det = (e[0] * (f[1] * g[2] - f[2] * g[1]) - f[0] * (e[1] * g[2] - e[2] * g[1]) + g[0] * (e[1] * f[2] - e[2] * f[1]))
    labels = set()
    for x in points:
        def d3(c0, c1, c2):
            return (c0[0] * (c1[1] * c2[2] - c1[2] * c2[1]) - c1[0] * (c0[1] * c2[2] - c0[2] * c2[1])
                    + c2[0] * (c0[1] * c1[2] - c0[2] * c1[1]))
        co = (Fraction(d3(x, f, g), det), Fraction(d3(e, x, g), det), Fraction(d3(e, f, x), det))
        labels.add(tuple(c - (c.numerator // c.denominator) for c in co))
    return labels, abs(det)


def polygon_vertices(points):
    """the vertices of the convex hull of finitely many points of Z^2 (monotone chain, exact integers)"""
    pts = sorted(set(points))

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for q in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], q) <= 0:
            lower.pop()
        lower.append(q)
    for q in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], q) <= 0:
            upper.pop()
        upper.append(q)
    return lower[:-1] + upper[:-1]


def equality_set_a(r):
    """the planar set A_r of Example 3.7(a), from its eight inequalities"""
    return [(x, y) for x in range(-2, 3 * r + 2) for y in range(-3, r + 3)
            if y >= -1 and x >= 0 and x + y >= 0 and y - 2 * x <= r - 2 and x <= 2 * r - 1 and x - r * y <= 2 * r - 1
            and x + y <= 3 * r - 4 and 2 * x + (2 * r - 3) * y <= 2 * r * r - 3 * r + 2]


def fibre_counts(points, r):
    """for each occupied class modulo r, the number of classes modulo 2 r that meet the set in it"""
    out = {}
    for c in classes(points, 2 * r):
        k = tuple(x % r for x in c)
        out[k] = out.get(k, 0) + 1
    return out


def has_dimension_three(pts):
    b0 = pts[0]
    vec = [tuple(p[i] - b0[i] for i in range(3)) for p in pts[1:]]
    return any(u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0]) + u[2] * (v[0] * w[1] - v[1] * w[0]) != 0
               for u, v, w in combinations(vec, 3))


def equality_examples(rmax):
    print("  Example 3.7: N_r and N_2r of the sets (a), (b), (c) for r >= 3 and (d) for both choices of L_r")
    for r in range(2, rmax + 1):
        row = ["r = %2d" % r]
        if r >= 3:
            Ar = equality_set_a(r)
            miss = sorted(set(product(range(r), repeat=2)) - classes(Ar, r))
            fa = fibre_counts(Ar, r)
            others = [v for k, v in fa.items() if k not in ((1, 0), (r - 1, r - 2))]
            check("Example 3.7(a), r = %d: A_r misses only the class of (0, -1), N_r = r^2 - 1 = %d, "
                  "N_2r = 2 (r^2 - 1), the fibre of (1, 0) meets 3 classes modulo 2, the class of (-1, -2) contains one "
                  "point, and the other fibres meet 2" % (r, r * r - 1),
                  miss == [(0, r - 1)] and N(Ar, r) == r * r - 1 and N(Ar, 2 * r) == 2 * (r * r - 1) and fa[(1, 0)] == 3
                  and sum(1 for q in Ar if (q[0] % r, q[1] % r) == (r - 1, r - 2)) == 1 and set(others) == {2})
            Ab = [(x, y, z) for (x, y) in Ar for z in range(2 * r)]
            fb = set(fibre_counts(Ab, r).values())
            check("Example 3.7(b), r = %d: A_r x {0, ..., 2r - 1} misses r classes modulo r, N_r = r (r^2 - 1), "
                  "N_2r = 4 N_r, and the fibres meet 6, 4 and 2 classes modulo 2" % r,
                  r ** 3 - N(Ab, r) == r and N(Ab, r) == r * (r * r - 1) and N(Ab, 2 * r) == 4 * N(Ab, r) and fb == {2, 4, 6})
            V = polygon_vertices(Ar)
            gen = [(x, y, 0) for (x, y) in V] + [(x, y, r) for (x, y) in V] + [
                (x, y, h) for x in (0, 2 * r - 1) for y in (0, 2 * r - 1) for h in (1, r - 1)]
            Ac = hull_points(gen)
            missc = sorted(set(product(range(r), repeat=3)) - classes(Ac, r))
            check("Example 3.7(c), r = %d: the set misses only the class of (0, -1, 0), N_r = r^3 - 1, "
                  "N_2r = 4 (r^3 - 1)" % r, missc == [(0, r - 1, 0)] and N(Ac, r) == r ** 3 - 1
                  and N(Ac, 2 * r) == 4 * (r ** 3 - 1))
            row.append("(a) %d %d  (b) %d %d  (c) %d %d" % (N(Ar, r), N(Ar, 2 * r), N(Ab, r), N(Ab, 2 * r), N(Ac, r),
                                                       N(Ac, 2 * r)))
        for second in (False, True):
            top = [(0, 0, r), (2 * r - 1, r * (2 * r - 1), r)] if second else [(0, 0, r), (2 * r - 1, 0, r)]
            gen = [(0, 0, 0), (2 * r - 1, 0, 0)] + top + [
                (x, y, h) for x in (0, 2 * r - 1) for y in (0, 2 * r - 1) for h in (1, r - 1)]
            Ad = hull_points(gen)
            fd = fibre_counts(Ad, r)
            dim3 = (not second) or all(has_dimension_three([q for q in Ad if (q[0] % r, q[1] % r, q[2] % r) == (a, 0, 0)])
                                       for a in range(r))
            check("Example 3.7(d), r = %d, %s choice of L_r: N_r = (r - 1) r^2 + r = %d, N_2r = 4 N_r, every "
                  "fibre meets exactly 4 classes modulo 2%s" % (
                      r, "second" if second else "first", (r - 1) * r * r + r,
                      ", and the fibres of the classes of (a, 0, 0) have dimension three" if second else ""),
                  N(Ad, r) == (r - 1) * r * r + r and N(Ad, 2 * r) == 4 * N(Ad, r) and set(fd.values()) == {4} and dim3)
            row.append("(d%d) %d %d" % (2 if second else 1, N(Ad, r), N(Ad, 2 * r)))
        print("    " + "  ".join(row))


def full_remark_example():
    """Remark 14.14: the lattice points of {0, ..., 2 r}^(d - 1) x {0, ..., r - 3}, for d = 2, 3 and r = 5, 7, 9"""
    print("  the sets of Remark 14.14")
    for d in (2, 3):
        for r in (5, 7, 9):
            k = (r - 1) // 2
            A = [x for x in product(*([range(2 * r + 1)] * (d - 1) + [range(r - 2)]))]
            occ = {tuple(t % r for t in x) for x in A}
            n = len(occ)
            G = list(product(range(r), repeat=d))
            missed = [w for w in G if w not in occ]
            # after the translation by -(r - 2) e_d the missed classes have the last coordinate 0 or 1, and they generate G
            U = [tuple(w[:-1]) + ((w[-1] - (r - 2)) % r,) for w in missed]
            span = {tuple([0] * d)}
            while True:
                bigger = span | {tuple((a[i] + b[i]) % r for i in range(d)) for a in span for b in U}
                if bigger == span:
                    break
                span = bigger
            fib = {}
            for x in A:
                fib.setdefault(tuple(t % r for t in x), set()).add(tuple(t % 2 for t in x))
            fmax = max(len(v) for v in fib.values())
            labels = {}
            for x in A:
                labels.setdefault(tuple(t % 2 for t in x), set()).add(tuple(t % r for t in x))
            even = [pi for pi in labels if pi[-1] == 0]
            print("    d = %d, r = %d: %d points, n = %d, %d missed classes, the largest number of classes modulo 2 in a class "
                  "modulo r %d, the labels of the classes modulo 2 with even last coordinate %s" % (
                      d, r, len(A), n, len(missed), fmax, sorted({len(labels[pi]) for pi in even})))
            check("Remark 14.14, d = %d, r = %d: n = (r - 2) r^(d - 1) = %d, the missed classes are those with the last "
                  "coordinate r - 2 or r - 1, after the translation by -(r - 2) e_d they generate G, no class modulo r meets more "
                  "than 2^(d - 1) classes modulo 2, and each of the %d classes modulo 2 with even last coordinate has "
                  "k r^(d - 1) = %d labels, so that 2 |Lambda_pi| - n = r^(d - 1) = %d" % (
                      d, r, (r - 2) * r ** (d - 1), len(even), k * r ** (d - 1), r ** (d - 1)),
                  n == (r - 2) * r ** (d - 1) and sorted(missed) == sorted(w for w in G if w[-1] in (r - 2, r - 1))
                  and len(span) == r ** d and fmax <= 2 ** (d - 1) and len(even) == 2 ** (d - 1)
                  and all(len(labels[pi]) == k * r ** (d - 1) for pi in even)
                  and all(2 * len(labels[pi]) - n == r ** (d - 1) for pi in even))


def part4(rmax_s3r):
    print("PART 4.  Examples")
    # Example 3.2
    for r in range(2, 6):
        for j in (2, 3):
            box = list(product(range(j * r), repeat=3))
            prism = list(product(range(r - 1), range(j * r), range(j * r)))
            ok_box = N(box, r) == r ** 3 and N(box, j * r) == j ** 3 * r ** 3
            ok_prism = N(prism, r) == (r - 1) * r * r and N(prism, j * r) == (r - 1) * j * j * r * r
            check("Example 3.2, r = %d, j = %d: the box with M_i = jr - 1 has N_r = r^3 and N_jr = j^3 r^3, the prism with "
                  "M_1 = r - 2 has N_r = (r - 1) r^2 and N_jr = j^2 N_r" % (r, j), ok_box and ok_prism)
    check("Example 3.2: the formula N_q = product of min(M_i + 1, q) for all boxes with M_i <= 5 and 1 <= q <= 7",
          all(N(list(product(range(M[0] + 1), range(M[1] + 1), range(M[2] + 1))), q)
              == min(M[0] + 1, q) * min(M[1] + 1, q) * min(M[2] + 1, q)
              for M in product(range(6), repeat=3) if M[0] <= M[1] <= M[2] for q in range(1, 8)))
    # the triangle after Proposition 3.4
    tri = [(x, y) for x in range(6) for y in range(4) if 2 * x - 5 * y <= 0 and 3 * x - 4 * y >= 0 and x + y <= 7]
    print("  the triangle with the vertices (0, 0), (5, 2), (4, 3): lattice points %s" % tri)
    check("the triangle has exactly the six lattice points (0,0) (2,1) (3,2) (4,2) (4,3) (5,2)",
          sorted(tri) == [(0, 0), (2, 1), (3, 2), (4, 2), (4, 3), (5, 2)])
    check("they meet the classes modulo 2 other than the class of (1, 1), and N_4 = 6 = 2 (2^2 - 1)",
          classes(tri, 2) == {(0, 0), (0, 1), (1, 0)} and N(tri, 4) == 6)
    check("this set is the translate by (4, 2) of {(-4, -2), (-2, -1), (-1, 0), (0, 0), (0, 1), (1, 0)}",
          sorted(tri) == sorted((a + 4, b + 2) for (a, b) in [(-4, -2), (-2, -1), (-1, 0), (0, 0), (0, 1), (1, 0)]))
    # Example 3.6
    for r in range(2, 9):
        A = [p for p in product(range(3 * r - 3), repeat=3) if sum(p) <= 3 * r - 4]
        nr, n2r = N(A, r), N(A, 2 * r)
        miss = sorted(set(product(range(r), repeat=3)) - classes(A, r))
        cnt = [sum(1 for c in product(range(2 * r), repeat=3) if sum(c) == k) for k in range(6 * r - 2)]
        form = all(cnt[k] == comb(k + 2, 2) - 3 * comb(max(k - 2 * r + 2, 0), 2) for k in range(2 * r - 2, 4 * r))
        check("Example 3.6, r = %d: N_r = r^3 - 1 = %d (missed class %s), N_2r = 4 r^3 - 6 r^2 + 2 = %d, the counts of "
              "coordinate sums k for 2r - 2 <= k <= 4r - 1, 3 r^2 at k = 3r - 2 and 3 r^2 - 2 at k = 3r - 3" % (
                  r, nr, miss[0] if miss else None, n2r),
              nr == r ** 3 - 1 and miss == [(r - 1, r - 1, r - 1)] and n2r == 4 * r ** 3 - 6 * r * r + 2 and form
              and cnt[3 * r - 2] == 3 * r * r and cnt[3 * r - 3] == 3 * r * r - 2)
    # the simplices S_(3,r)
    print("  the simplices S_(3,r): lattice points from the inequalities W_i >= T and from the quoted description")
    for r in range(2, rmax_s3r + 1):
        P = s3r_points_W(r)
        Q = s3r_points_lex(r)
        A = [y[:3] for y in P]
        nr, n2r = N(A, r), N(A, 2 * r)
        miss = sorted(set(product(range(r), repeat=3)) - classes(A, r))
        print("    r = %2d: %6d points, N_r = %5d, N_2r = %6d, missed classes modulo r: %s" % (r, len(P), nr, n2r, miss))
        check("S_(3,%d): the two lists agree, the entries are nonnegative, exactly the class of 0 is missed modulo r, and "
              "N_2r = 4 (r^3 - 1)" % r, P == Q and all(min(y) >= 0 for y in P) and miss == [(0, 0, 0)]
              and nr == r ** 3 - 1 and n2r == 4 * (r ** 3 - 1))
    equality_examples(13)
    # Remark 4.3
    simplex = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for t in range(2, 7):
        pts = hull_points([tuple(t * x for x in v) for v in simplex])
        check("Remark 4.3(a), t = %d: the lattice points of t C have the coordinate sums 0, ..., t, so they meet t + 1 of the "
              "m cosets of x_1 + x_2 + x_3 = 0 mod m for m = t + 1, t + 2, t + 3" % t,
              sorted({sum(p) for p in pts}) == list(range(t + 1))
              and all(len({sum(p) % m for p in pts}) == t + 1 for m in (t + 1, t + 2, t + 3)))
    T121 = [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 2, 1)]
    pts1 = hull_points(T121)
    pts2 = hull_points([tuple(2 * x for x in v) for v in T121])
    check("Remark 4.3(b): conv{0, e_1, e_3, (1, 2, 1)} is empty, its vertices have even x_2, and its lattice points "
          "meet 1 of the 2 cosets, while those of its double meet both",
          sorted(pts1) == sorted(T121) and all(v[1] % 2 == 0 for v in T121) and len({p[1] % 2 for p in pts1}) == 1
          and len({p[1] % 2 for p in pts2}) == 2)
    sq = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)]
    check("Remark 4.3(c): for the unit square in the plane x_3 = 0 and t = 2, ..., 6 the lattice points of t C meet one coset "
          "of x_3 = 0 mod t + 2", all(len({p[2] % (t + 2) for p in product(range(t + 1), range(t + 1), (0,))}) == 1
                                       for t in range(2, 7)))
    # Lemma 4.1
    count_empty, count_ok = 0, 0
    for q in range(1, 31):
        for p in range(q):
            V = [(0, 0, 0), (1, 0, 0), (0, 0, 1), (p, q, 1)]
            pts = hull_points(V)
            empty = sorted(pts) == sorted(V)
            if empty != (gcd(p, q) == 1):
                check("T(%d, %d) is empty exactly when p and q are coprime" % (p, q), False)
            if empty:
                count_empty += 1
                labels, det = coset_labels(hull_points([tuple(2 * x for x in v) for v in V]), ((1, 0, 0), (0, 0, 1), (p, q, 1)))
                if len(labels) == det == q:
                    count_ok += 1
    print("  Lemma 4.1: %d empty tetrahedra T(p, q) = conv{0, e_1, e_3, (p, q, 1)} with 0 <= p < q <= 30" % count_empty)
    check("Lemma 4.1: T(p, q) with 0 <= p < q <= 30 is empty exactly when p and q are coprime, and for each empty one the "
          "lattice points of 2 T meet all q cosets of the lattice spanned by its edges at 0", count_empty == count_ok
          and count_empty == sum(1 for q in range(1, 31) for p in range(q) if gcd(p, q) == 1))
    # the paragraph after the proof of Lemma 4.1: the coordinates of the doubled empty tetrahedron
    ok = True
    for q in range(2, 31):
        Tq = [(0, 0, 0), (2 * q, 0, 0), (0, 0, 2), (0, 2 * q, 2)]
        pts2 = set(hull_points(Tq))
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            pp = (-p) % q
            # the map e_1 -> (q, 0, 0), e_2 -> (-p, 1, 0), e_3 -> (0, 0, 1) carries T(p, q) = conv{0, e_1, e_3, (p, q, 1)}
            # onto conv{0, (q, 0, 0), (0, 0, 1), (0, q, 1)} and Z^3 onto q Z x q Z x Z + Z (p', 1, 0)
            img = lambda x: (q * x[0] - p * x[1], x[1], x[2])
            # the lattice q Z x q Z x Z + Z (p', 1, 0) is the set of the (a, b, c) with a = p' b modulo q, of index q
            in_lat = lambda y: (y[0] - pp * y[1]) % q == 0
            ok = ok and [img(v) for v in [(0, 0, 0), (1, 0, 0), (0, 0, 1), (p, q, 1)]] == [(0, 0, 0), (q, 0, 0), (0, 0, 1), (0, q, 1)]
            ok = ok and all(in_lat(img(e)) for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
            ok = ok and abs(det_vectors(img((1, 0, 0)), img((0, 1, 0)), img((0, 0, 1)))) == q
            pts = [((i * pp) % q, i, 1) for i in range(1, q)]
            ok = ok and all(y in pts2 and in_lat(y) for y in pts)
            cosets = {(y[0] % q, y[1] % q) for y in pts}
            ok = ok and len(cosets) == q - 1 and (0, 0) not in cosets
    check("after the proof of Lemma 4.1: for 2 <= q <= 30 and 1 <= p < q coprime to q, with p' = -p mod q, the linear "
          "map e_1 -> (q, 0, 0), e_2 -> (-p, 1, 0), e_3 -> (0, 0, 1) carries T(p, q) onto conv{0, (q, 0, 0), (0, 0, 1), (0, q, 1)} "
          "and Z^3 onto the lattice q Z x q Z x Z + Z (p', 1, 0), and the points (i p' mod q, i, 1), 1 <= i <= q - 1, lie in "
          "the doubled tetrahedron and in that lattice, in q - 1 different cosets of q Z x q Z x Z other than the coset of 0",
          ok)
    # Example 3.14
    TV = [(5, -4, -2), (0, 1, 0), (0, 0, 1), (-5, 3, 1)]
    TA = [(0, 0, 0)] + TV
    BS20 = [(0, 0, 0), (1, 0, 0), (0, 0, 1), (2, 5, 1), (-3, -5, -2)]
    EV55 = [(0, -2, 1), (1, 0, -1), (1, 1, 1), (-2, 1, -1)]
    E55 = [(0, 0, 0)] + EV55
    BS20V = [p for p, d in zip(BS20, five_dets(BS20)) if d != 20]
    mapsQ = unimodular_maps(TV, BS20V)
    mapsE = unimodular_maps(TV, EV55)
    for name, mp in (("the five points with the volume vector (-20, 5, 5, 5, 5)", mapsQ), ("E_(5,5)", mapsE)):
        if mp:
            print("    T onto the tetrahedron of %s: x -> M x + t with M = %s, t = %s" % (name, mp[0][0], mp[0][1]))
    check("Example 3.14: the lattice points of T are 0, v_1, v_2, v_3, v_4, and the five tetrahedra on four of them "
          "have the normalised volumes 20, 5, 5, 5, 5. The same holds for the five points (0, 0, 0), (1, 0, 0), (0, 0, 1), "
          "(2, 5, 1), (-3, -5, -2), which are the lattice points of their convex hull, and for the lattice points of "
          "conv{(0, -2, 1), (1, 0, -1), (1, 1, 1), (-2, 1, -1)}, which are its vertices and 0. In each case the differences of "
          "the five points generate a subgroup of index 5",
          sorted(hull_points(TV)) == sorted(TA) and five_dets(TA) == [20, 5, 5, 5, 5]
          and sorted(hull_points(BS20)) == sorted(BS20) and sorted(five_dets(BS20)) == [5, 5, 5, 5, 20]
          and sorted(hull_points(EV55)) == sorted(E55) and five_dets(E55) == [20, 5, 5, 5, 5]
          and lattice_index(TA) == lattice_index(BS20) == lattice_index(E55) == 5)
    check("Example 3.14: T is carried onto each of the other two tetrahedra by an affine map x -> M x + t with an "
          "integer matrix M of determinant 1 or -1", len(mapsQ) > 0 and len(mapsE) > 0)
    c = lambda x: (Fraction(x[0], 5), x[1] + Fraction(4 * x[0], 5), x[2] + Fraction(2 * x[0], 5))
    S5 = [c(x) for x in TA]
    R5 = [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 1, 1), (-2, -1, -2)]
    R5V = [p for p, d in zip(R5, five_dets(R5)) if d != 4]
    check("Example 3.14: in the basis (5, -4, -2), e_2, e_3 the five points of T are 0, e_1, e_2, e_3, -(1, 1, 1), "
          "with the normalised volumes 4, 1, 1, 1, 1, the same as for (0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 1, 1), "
          "(-2, -1, -2), onto whose convex hull an affine map with an integer matrix of determinant 1 or -1 carries them",
          S5 == [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)]
          and five_dets([tuple(int(v) for v in p) for p in S5]) == [4, 1, 1, 1, 1] and sorted(five_dets(R5)) == [1, 1, 1, 1, 4]
          and len(unimodular_maps([tuple(int(v) for v in p) for p in S5[1:]], R5V)) > 0)
    # the example after Theorem 11.7: r = j = 2 in rank two
    T = [(0, 0), (1, 3), (3, 2)]
    lo, hi = [min(p[i] for p in T) for i in (0, 1)], [max(p[i] for p in T) for i in (0, 1)]

    def inside(x, y):
        side = []
        for k in range(3):
            (a, b), (c, d) = T[k], T[(k + 1) % 3]
            side.append((c - a) * (y - b) - (d - b) * (x - a))
        return all(t >= 0 for t in side) or all(t <= 0 for t in side)
    E = [(x, y) for x in range(lo[0], hi[0] + 1) for y in range(lo[1], hi[1] + 1) if inside(x, y)]
    cls = {}
    for p in E:
        cls.setdefault((p[0] % 2, p[1] % 2), []).append(p)
    prim = all(len(v) == 2 and gcd(abs(v[1][0] - v[0][0]) // 2, abs(v[1][1] - v[0][1]) // 2) == 1 for v in cls.values())
    collinear = max(len([p for p in E if (b[0] - a[0]) * (p[1] - a[1]) == (b[1] - a[1]) * (p[0] - a[0])])
                    for a, b in combinations(E, 2))
    check("after Theorem 11.7: the lattice points of the triangle with the vertices (0, 0), (1, 3), (3, 2) are (0, 0), "
          "(1, 1), (1, 2), (1, 3), (2, 2), (3, 2). They meet three classes modulo 2 with two points in each, so N_2 = 3, every "
          "fibre modulo 2 is a pair of points with a primitive difference, N_4 = 6 = 2 N_2, and at most three of them lie on "
          "a line", sorted(E) == [(0, 0), (1, 1), (1, 2), (1, 3), (2, 2), (3, 2)] and N(E, 2) == 3 and prim
          and N(E, 4) == 6 and collinear == 3)
    # the rectangles of the introduction, in rank two
    js = range(2, 7)
    where = "the paragraph after Theorem 1.1"
    ok = True
    for r in range(2, 13):
        for j in js:
            R = [(x, y) for x in range(j * r) for y in range(r - 1)]
            ok = ok and N(R, r) == r * (r - 1) < r * r and N(R, j * r) == j * N(R, r)
    check("%s: the rectangle {0, ..., j r - 1} x {0, ..., r - 2} misses a class modulo r and has N_jr = j N_r, for "
          "2 <= r <= 12 and j = %s" % (where, ", ".join(map(str, js))), ok)
    full_remark_example()
    print()


# ------------------------------------------------------------------------------------------------------------------
# Part 5.  The experiment.  Lattice-convex sets are given as the lattice points of polytopes {x : a . x <= b}.
# F1: dilates m P + v of fixed polytopes P, m = 1, 2, ..., for v = 0 and two rational vectors v.
# F2: pseudo-random polytopes in the box {0, ..., M}^3, from the linear congruential generator below.
# F3: pseudo-random lattice simplices with vertices in {0, ..., M}^3, their facet inequalities found from the vertices.
# F4: the boxes with M_1 <= M_2 <= M_3 <= 11 and the simplices S_(3,r), r = 2, ..., 8.
# Sets that are translates of a set seen before are skipped, so that each set is counted once.
# ------------------------------------------------------------------------------------------------------------------
class LCG:
    """x -> 16807 x mod (2^31 - 1), the minimal standard generator"""

    def __init__(self, seed):
        self.x = seed

    def next(self):
        self.x = (16807 * self.x) % 2147483647
        return self.x

    def randint(self, a, b):
        return a + self.next() % (b - a + 1)


F1_POLYTOPES = [
    ("unit simplex conv{0, e1, e2, e3}", [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)], 22),
    ("cube [0, 1]^3", list(product((0, 1), repeat=3)), 10),
    ("cross-polytope conv{+-e1, +-e2, +-e3}", [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)], 13),
    ("T(1, 2) = conv{0, e1, e3, (1, 2, 1)}", [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 2, 1)], 16),
    ("T(1, 3) = conv{0, e1, e3, (1, 3, 1)}", [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 3, 1)], 14),
    ("T(2, 5) = conv{0, e1, e3, (2, 5, 1)}", [(0, 0, 0), (1, 0, 0), (0, 0, 1), (2, 5, 1)], 12),
    ("T(3, 7) = conv{0, e1, e3, (3, 7, 1)}", [(0, 0, 0), (1, 0, 0), (0, 0, 1), (3, 7, 1)], 11),
    ("the set C = conv{[0, 2]^2 x {0}, (0, 0, 1), (2, 0, 1), (0, 1, 1)}", [(0, 0, 0), (2, 0, 0), (0, 2, 0), (2, 2, 0), (0, 0, 1), (2, 0, 1), (0, 1, 1)], 9),
    ("triangular prism conv{0, e1, e2} x [0, 1]", [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1)], 13),
    ("Reeve tetrahedron conv{0, e1, e2, (1, 1, 2)}", [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 2)], 16),
    ("simplex conv{0, 2 e1, 3 e2, 5 e3}", [(0, 0, 0), (2, 0, 0), (0, 3, 0), (0, 0, 5)], 8),
    ("octahedron-like conv{0, e1 + e2, e2 + e3, e1 + e3, e1 + e2 + e3}",
     [(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1)], 14),
    ("pyramid conv{[0, 2]^2 x {0}, (1, 1, 2)}", [(0, 0, 0), (2, 0, 0), (0, 2, 0), (2, 2, 0), (1, 1, 2)], 11),
    ("simplex conv{0, e1, e2, 2 e3}", [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 2)], 18),
    ("simplex conv{0, e1, 2 e2, 3 e3}", [(0, 0, 0), (1, 0, 0), (0, 2, 0), (0, 0, 3)], 14),
    ("simplex conv{e1, e2, e3, (1, 1, 1)}", [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)], 16),
    ("cross-polytope stretched conv{+-e1, +-e2, +-2 e3}", [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 2), (0, 0, -2)], 9),
]
TRANSLATES = [(Fraction(0), Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)),
              (Fraction(2, 7), Fraction(3, 5), Fraction(5, 6))]
RS = range(2, 9)
JS = (2, 3)
DOUBLING_TEXT = "every r"


def DOUBLING(r):
    """the moduli r for which the paper proves N_2r <= 4 N_r for every set that misses a class modulo r"""
    return True




def TRIPLING(r, j):
    """the inequality N_jr <= j^2 N_r for every set that misses a class modulo r is proved"""
    return True


def translate_dilate(ineqs, m, v):
    """the integer inequalities of m P + v from those of P"""
    D = 1
    for c in v:
        D = D * c.denominator // gcd(D, c.denominator)
    w = [int(c * D) for c in v]
    return [(tuple(D * x for x in a), D * m * b + sum(a[i] * w[i] for i in range(3))) for (a, b) in ineqs]


def normal_form(points):
    """a digest of the set after the translation that moves its least point to 0"""
    m = min(points)
    nf = tuple(sorted((p[0] - m[0], p[1] - m[1], p[2] - m[2]) for p in points))
    return hashlib.blake2b(repr(nf).encode("ascii"), digest_size=16).digest()


class Stats:
    def __init__(self):
        self.sets = 0
        self.cases = 0
        self.eq = 0
        self.nontriv = 0
        self.best = Fraction(0)
        self.best_where = None
        self.best_nt = Fraction(0)
        self.best_nt_where = None
        self.below = Fraction(0)
        self.below_where = None
        self.bounds = 0
        self.dbl = 0
        self.eq_nt = 0
        self.eq_nt_list = []
        self.ctrl_cases = 0
        self.ctrl_best = Fraction(0)
        self.ctrl_where = None
        self.ctrl_over = 0
        self.by_rj = {}


def evaluate(points, label, st, total):
    """all cases (r, j) of one set: the ratio N_jr / (j^2 N_r), and the bounds that the paper proves"""
    st.sets += 1
    total.sets += 1
    cache = {}

    def cl(q):
        if q not in cache:
            cache[q] = {(x % q, y % q, z % q) for (x, y, z) in points}
        return cache[q]

    for r in RS:
        cr = cl(r)
        nr = len(cr)
        missed = r ** 3 - nr
        for j in JS:
            cj = cl(j * r)
            njr = len(cj)
            ratio = Fraction(njr, j * j * nr)
            if missed == 0:
                for s in (st, total):
                    s.ctrl_cases += 1
                    if ratio > 1:
                        s.ctrl_over += 1
                    if ratio > s.ctrl_best:
                        s.ctrl_best, s.ctrl_where = ratio, (label, r, j, nr, njr)
                continue
            fib = {}
            for c in cj:
                k = (c[0] % r, c[1] % r, c[2] % r)
                fib[k] = fib.get(k, 0) + 1
            fmax = max(fib.values())
            nontrivial = fmax > j * j
            for s in (st, total):
                s.cases += 1
                key = (r, j)
                row = s.by_rj.setdefault(key, [0, 0, Fraction(0), 0])
                row[0] += 1
                if nontrivial:
                    row[1] += 1
                    if ratio > row[2]:
                        row[2] = ratio
                if ratio == 1:
                    s.eq += 1
                    row[3] += 1
                if nontrivial:
                    s.nontriv += 1
                    if ratio == 1:
                        s.eq_nt += 1
                        s.eq_nt_list.append((label, r, j))
                    if ratio > s.best_nt:
                        s.best_nt, s.best_nt_where = ratio, (label, r, j, nr, njr)
                    if s.below < ratio < 1:
                        s.below, s.below_where = ratio, (label, r, j, nr, njr)
                if ratio > s.best:
                    s.best, s.best_where = ratio, (label, r, j, nr, njr)
            if ratio > 1:
                print("  A SET WITH A MISSED CLASS AND RATIO LARGER THAN 1: %s, r = %d, j = %d, N_r = %d, N_jr = %d" % (
                    label, r, j, nr, njr))
                print("  its points: %s" % sorted(points))
                check("N_jr <= j^2 N_r holds for every case of the experiment with a missed class", False)
            # the bounds of the paper on the same sets
            bad = []
            if fmax > (7 if j == 2 else 13):
                bad.append("Proposition 2.20")
            if j == 2 and njr > 4 * nr + 3 * (missed - 1):
                bad.append("Theorem 1.3(b)")
            if j == 3 and r in (5, 7) and njr > 9 * nr:
                bad.append("Theorem 1.1")
            if j == 2 and njr > 4 * nr and DOUBLING(r):
                bad.append("the doubling inequality")
            if njr > j * j * nr and TRIPLING(r, j):
                bad.append("the inequality N_jr <= j^2 N_r")
            if nontrivial and r >= 3 and nr < L(r):
                bad.append("Theorem 2.13")
            if bad:
                print("  %s: r = %d, j = %d, N_r = %d, N_jr = %d" % (", ".join(bad), r, j, nr, njr))
                check("the bounds of the paper hold on the sets of the experiment", False)
            st.bounds += 1
            total.bounds += 1
            if j == 2 and DOUBLING(r):
                total.dbl += 1


def show_stats(name, st):
    print("    %s: %d sets, %d cases with a missed class, %d with ratio 1, %d nontrivial (%d of them with ratio 1, %d with j = 3)" % (
        name, st.sets, st.cases, st.eq, st.nontriv, st.eq_nt, sum(v[1] for k, v in st.by_rj.items() if k[1] == 3)))
    if st.cases:
        print("      largest ratio %s at %s" % (frac_text(st.best), st.best_where))
    if st.nontriv:
        print("      largest ratio in a nontrivial case %s = %s... at %s" % (
            frac_text(st.best_nt), decimal_digits(st.best_nt, 4), st.best_nt_where))
    if st.below:
        print("      largest ratio below 1 in a nontrivial case %s = %s... at %s" % (
            frac_text(st.below), decimal_digits(st.below, 4), st.below_where))
    if st.ctrl_cases:
        print("      control, sets that meet every class modulo r: %d cases, %d with ratio larger than 1, largest %s at %s" % (
            st.ctrl_cases, st.ctrl_over, frac_text(st.ctrl_best), st.ctrl_where))


def part5(nrandom, nsimplices):
    print("PART 5.  The ratio N_jr / (j^2 N_r) for r = 2, ..., 8 and j = 2, 3")
    print("  A case is a set and a pair (r, j) such that the set misses a class modulo r. It is nontrivial if some class")
    print("  modulo r contains points of the set in more than j^2 classes modulo jr. The control takes the cases where")
    print("  the set meets every class modulo r.")
    total = Stats()
    seen = set()
    fam = []
    # F1
    st = Stats()
    for (name, verts, mmax) in F1_POLYTOPES:
        ineqs = facets(verts)
        print("  F1  %s, m = 1, ..., %d, facets %s" % (name, mmax, " ".join("%s.x<=%d" % (list(a), b) for a, b in ineqs)))
        for m in range(1, mmax + 1):
            for v in TRANSLATES:
                ie = translate_dilate(ineqs, m, v)
                lo = [min(m * p[i] for p in verts) - 1 for i in range(3)]
                hi = [max(m * p[i] for p in verts) + 1 for i in range(3)]
                pts = points_ineq(ie, lo, hi)
                if not pts:
                    continue
                nf = normal_form(pts)
                if nf in seen:
                    continue
                seen.add(nf)
                evaluate(pts, "F1 %s, m = %d, v = (%s)" % (name, m, ", ".join(frac_text(c) for c in v)), st, total)
    fam.append(("F1", st))
    # F2
    st = Stats()
    gen = LCG(20261223)
    made = 0
    while made < nrandom:
        M = gen.randint(3, 20)
        c = tuple(gen.randint(0, M) for _ in range(3))
        k = gen.randint(3, 8)
        spread = gen.randint(1, 3)
        ineqs = []
        for _ in range(k):
            a = (0, 0, 0)
            while a == (0, 0, 0):
                a = tuple(gen.randint(-4, 4) for _ in range(3))
            b = sum(a[i] * c[i] for i in range(3)) + gen.randint(0, spread * M)
            ineqs.append((a, b))
        made += 1
        pts = points_ineq(ineqs, (0, 0, 0), (M, M, M))
        nf = normal_form(pts)
        if nf in seen:
            continue
        seen.add(nf)
        evaluate(pts, "F2 number %d, M = %d, inequalities %s" % (made, M, ineqs), st, total)
    fam.append(("F2", st))
    # F3
    st = Stats()
    made = 0
    while made < nsimplices:
        M = gen.randint(4, 30)
        V = [tuple(gen.randint(0, M) for _ in range(3)) for _ in range(4)]
        made += 1
        ineqs = facets(V)
        if len(ineqs) < 4:
            continue
        lo = [min(p[i] for p in V) for i in range(3)]
        hi = [max(p[i] for p in V) for i in range(3)]
        pts = points_ineq(ineqs, lo, hi)
        nf = normal_form(pts)
        if nf in seen:
            continue
        seen.add(nf)
        evaluate(pts, "F3 number %d, the simplex with the vertices %s" % (made, V), st, total)
    fam.append(("F3", st))
    # F4
    st = Stats()
    for M in product(range(12), repeat=3):
        if M[0] <= M[1] <= M[2]:
            pts = list(product(range(M[0] + 1), range(M[1] + 1), range(M[2] + 1)))
            nf = normal_form(pts)
            if nf in seen:
                continue
            seen.add(nf)
            evaluate(pts, "F4 box %s" % (M,), st, total)
    for r in range(2, 9):
        pts = [y[:3] for y in s3r_points_W(r)]
        nf = normal_form(pts)
        if nf not in seen:
            seen.add(nf)
            evaluate(pts, "F4 S_(3,%d)" % r, st, total)
    fam.append(("F4", st))
    print("  results (each set counted once, a set that appears again in a later family is skipped)")
    for name, s in fam:
        show_stats(name, s)
    show_stats("all", total)
    print("  by r and j: cases with a missed class, nontrivial cases, largest ratio in a nontrivial case, cases with ratio 1")
    for r in RS:
        cells = []
        for j in JS:
            row = total.by_rj.get((r, j), [0, 0, Fraction(0), 0])
            cells.append("j = %d: %5d %5d %-9s %4d" % (j, row[0], row[1], frac_text(row[2]) if row[1] else "-", row[3]))
        print("    r = %d  %s" % (r, "   ".join(cells)))
    check("no case with a missed class has N_jr > j^2 N_r", total.best <= 1)
    check("in all %d cases with a missed class the bounds of Proposition 2.20, Theorem 1.3(b) and "
          "Theorem 2.13 hold" % total.bounds, total.bounds == total.cases)
    check("in all %d cases with a missed class and j = 2 and %s the doubling inequality N_2r <= 4 N_r holds" % (
        total.dbl, DOUBLING_TEXT), total.dbl == sum(v[0] for k, v in total.by_rj.items() if k[1] == 2 and DOUBLING(k[0])))
    check("in all %d cases with a missed class the inequality N_jr <= j^2 N_r of Theorem 1.1 holds" % total.cases,
          total.best <= 1)
    check("the control: some set that meets every class modulo r has N_jr > j^2 N_r", total.ctrl_best > 1)
    check("there are nontrivial cases", total.nontriv > 0)
    sets = dict((name, st.sets) for name, st in fam)
    nt3 = sum(v[1] for k, v in total.by_rj.items() if k[1] == 3)
    best3 = max(v[2] for k, v in total.by_rj.items() if k[1] == 3)
    check("the numbers of Section 3.7: 57888 sets, from 17 polytopes with 3 vectors v, 37394 polytopes in a box "
          "and 19664 simplices, 513152 cases with a missed class, 16939 nontrivial cases, 372 of them with j = 3, 458 cases with "
          "ratio 1",
          total.sets == 57888 and len(F1_POLYTOPES) == 17 and len(TRANSLATES) == 3 and sets["F2"] == 37394
          and sets["F3"] == 19664 and total.cases == 513152 and total.nontriv == 16939 and nt3 == 372 and total.eq == 458)
    check("the nontrivial cases with ratio 1 are the six simplices S_(3,r) for 3 <= r <= 8 with j = 2",
          sorted(total.eq_nt_list) == sorted(("F4 S_(3,%d)" % r, r, 2) for r in range(3, 9)))
    check("in the other nontrivial cases the largest ratio is 12/13 for j = 2, at N_3 = 26 and N_6 = 96, and 25/36 for j = 3",
          total.below == Fraction(12, 13) and total.below_where[1:] == (3, 2, 26, 96) and best3 == Fraction(25, 36))
    check("among the 297280 cases in which the set meets every class modulo r the ratio exceeds 1 in 187259",
          total.ctrl_cases == 297280 and total.ctrl_over == 187259)
    print()
    return total, fam


def columns_ineq(ineqs, lo, hi):
    """the lattice points of the box lo <= x <= hi with a . x <= b for every (a, b) in ineqs, as the columns (x, y, z_0, z_1)
    of the points (x, y, z) with z_0 <= z <= z_1"""
    zc = [(a, b) for (a, b) in ineqs if a[2] != 0]
    xy = [(a, b) for (a, b) in ineqs if a[2] == 0]
    out = []
    for x in range(lo[0], hi[0] + 1):
        for y in range(lo[1], hi[1] + 1):
            if any(a[0] * x + a[1] * y > b for (a, b) in xy):
                continue
            z0, z1 = lo[2], hi[2]
            for (a, b) in zc:
                rest = b - a[0] * x - a[1] * y
                if a[2] > 0:
                    z1 = min(z1, rest // a[2])
                else:
                    z0 = max(z0, ceil_div(rest, a[2]))
            if z0 <= z1:
                out.append((x, y, z0, z1))
    return out


def N_columns(cols, q):
    """N_q of the set given by columns (the last two entries of a column are the first and the last value of the last
    coordinate, the other entries are the other coordinates)"""
    full = (1 << q) - 1
    seen = {}
    for c in cols:
        z0, z1 = c[-2], c[-1]
        if z1 - z0 + 1 >= q:
            mask = full
        else:
            mask = ((1 << (z1 - z0 + 1)) - 1) << (z0 % q)
            mask = (mask | (mask >> q)) & full
        key = tuple(x % q for x in c[:-2])
        seen[key] = seen.get(key, 0) | mask
    return sum(bin(v).count("1") for v in seen.values())


def random_inequalities(gen, M, dim):
    """the pseudo-random inequalities of the family F2, in dimension dim, for the box {0, ..., M}^dim"""
    c = tuple(gen.randint(0, M) for _ in range(dim))
    k = gen.randint(3, 8)
    spread = gen.randint(1, 3)
    ineqs = []
    for _ in range(k):
        a = tuple([0] * dim)
        while a == tuple([0] * dim):
            a = tuple(gen.randint(-4, 4) for _ in range(dim))
        ineqs.append((a, sum(a[i] * c[i] for i in range(dim)) + gen.randint(0, spread * M)))
    return ineqs


def columns_ineq2(ineqs, M):
    """the lattice points of {0, ..., M}^2 with a . x <= b, as the columns (x, y_0, y_1)"""
    out = []
    for x in range(M + 1):
        y0, y1 = 0, M
        ok = True
        for (a, b) in ineqs:
            rest = b - a[0] * x
            if a[1] > 0:
                y1 = min(y1, rest // a[1])
            elif a[1] < 0:
                y0 = max(y0, ceil_div(rest, a[1]))
            elif rest < 0:
                ok = False
        if ok and y0 <= y1:
            out.append((x, y0, y1))
    return out


# the simplex K of [Aqu, Section 4] in R^4, given by the five inequalities w . x >= c
K4 = [((-5, -7, -8, -9), -57), ((9, 4, 2, 1), 15), ((-1, 8, 3, 1), 7), ((-1, -2, 7, 2), -1), ((-2, -3, -4, 5), -17)]


def rank_of(vectors):
    """the rank of a list of integer vectors, by exact elimination"""
    rows = [[Fraction(x) for x in v] for v in vectors]
    rank, col = 0, 0
    ncol = len(rows[0]) if rows else 0
    while rank < len(rows) and col < ncol:
        piv = next((i for i in range(rank, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col] != 0:
                f = rows[i][col] / rows[rank][col]
                rows[i] = [rows[i][k] - f * rows[rank][k] for k in range(ncol)]
        rank += 1
        col += 1
    return rank


def part5_pairs(nsets, nplanar):
    print("PART 5, continued.  The inequality N_s / s^3 <= N_r / r^3 for pairs of Theorem 1.5(b)")
    pairs = EXPECT["nota30"]
    print("  the %d pairs of B+ minus B with s <= 30 that are not pairs of part (a): %s" % (len(pairs), pairs_text(pairs)))
    print("  F5: %d further pseudo-random polytopes of the kind F2 in the boxes {0, ..., M}^3 with 25 <= M <= 60 (seed "
          "20261226), counted by columns. A case is nontrivial if N_s < |A| and N_r < r^3." % nsets)
    gen = LCG(20261226)
    moduli = sorted({q for p in pairs for q in p})
    agree = True
    stat = {p: [0, Fraction(0), None] for p in pairs}
    worst = Fraction(0)
    npoints = 0
    for number in range(1, nsets + 1):
        M = gen.randint(25, 60)
        ineqs = random_inequalities(gen, M, 3)
        cols = columns_ineq(ineqs, (0, 0, 0), (M, M, M))
        n = sum(c[3] - c[2] + 1 for c in cols)
        npoints += n
        if n == 0:
            continue
        counts = {q: N_columns(cols, q) for q in moduli}
        if number <= 3:
            pts = points_ineq(ineqs, (0, 0, 0), (M, M, M))
            agree = agree and len(pts) == n and all(N(pts, q) == counts[q] for q in moduli)
        for (r, s) in pairs:
            nr, ns = counts[r], counts[s]
            q = Fraction(ns * r ** 3, nr * s ** 3)
            worst = max(worst, q)
            if q > 1:
                print("  A SET WITH N_s / s^3 > N_r / r^3: F5 number %d, M = %d, inequalities %s, (r, s) = (%d, %d)" % (
                    number, M, ineqs, r, s))
            if ns < n and nr < r ** 3:
                st = stat[(r, s)]
                st[0] += 1
                if q > st[1]:
                    st[1], st[2] = q, (number, M, n, nr, ns)
    print("  %d sets with %d points in all" % (nsets, npoints))
    print("  for each pair: the nontrivial cases, and the largest ratio (N_s / s^3) / (N_r / r^3) in them (set number, M, |A|, "
          "N_r, N_s)")
    for p in pairs:
        st = stat[p]
        print("    (%d, %d): %3d nontrivial cases, largest ratio %s = %s... at %s" % (
            p[0], p[1], st[0], frac_text(st[1]), decimal_digits(st[1], 4), st[2]))
    check("F5: on the first three sets the counts by columns agree with the counts over the list of the points", agree)
    check("F5: for the %d pairs and the %d sets N_s / s^3 <= N_r / r^3 holds, and every pair has nontrivial cases (%d in all, "
          "the largest ratio in them %s...)" % (len(pairs), nsets, sum(st[0] for st in stat.values()),
                                                decimal_digits(max(st[1] for st in stat.values()), 4)),
          worst <= 1 and all(st[0] > 0 for st in stat.values()) and all(part_b(*p) for p in pairs))
    # rank two: Lemma 13.2
    pairs2 = [(r, s) for s in range(3, 31) for r in range(2, s) if r * (s - r) >= 2 * (r + s - gcd(r, s))
              and s % r != 0]
    print("  rank two, Lemma 13.2: the %d pairs with s <= 30, r (s - r) >= 2 (r + s - gcd(r, s)) and r not dividing "
          "s, on %d pseudo-random polygons in the boxes {0, ..., M}^2 with 25 <= M <= 60" % (len(pairs2), nplanar))
    gen = LCG(20261227)
    moduli = sorted({q for p in pairs2 for q in p})
    nontriv = 0
    worst2 = Fraction(0)
    worst2_nt, where2 = Fraction(0), None
    agree2 = True
    for number in range(1, nplanar + 1):
        M = gen.randint(25, 60)
        ineqs = random_inequalities(gen, M, 2)
        cols = columns_ineq2(ineqs, M)
        n = sum(c[2] - c[1] + 1 for c in cols)
        if n == 0:
            continue
        counts = {q: N_columns(cols, q) for q in moduli}
        if number <= 3:
            pts = [(c[0], y) for c in cols for y in range(c[1], c[2] + 1)]
            agree2 = agree2 and all(len({(x % q, y % q) for (x, y) in pts}) == counts[q] for q in moduli)
        for (r, s) in pairs2:
            q = Fraction(counts[s] * r * r, counts[r] * s * s)
            worst2 = max(worst2, q)
            if counts[s] < n and counts[r] < r * r:
                nontriv += 1
                if q > worst2_nt:
                    worst2_nt, where2 = q, (number, M, n, r, s, counts[r], counts[s])
    print("  %d nontrivial cases (N_s < |A| and N_r < r^2), the largest ratio (N_s / s^2) / (N_r / r^2) in them %s = %s... at "
          "%s (set number, M, |A|, r, s, N_r, N_s)" % (nontriv, frac_text(worst2_nt), decimal_digits(worst2_nt, 4), where2))
    check("rank two: on the first three polygons the counts by columns agree with the counts over the points", agree2)
    check("rank two: N_s / s^2 <= N_r / r^2 holds for these %d pairs on all %d polygons, with %d nontrivial cases" % (
        len(pairs2), nplanar, nontriv), worst2 <= 1 and nontriv > 0)
    # the control: the simplex K of [Aqu, Section 4] in rank four and the pair (2, 3)
    pts4 = [x for x in product(range(-1, 7), repeat=4)
            if all(sum(w[i] * x[i] for i in range(4)) >= c for (w, c) in K4)]
    n2 = len({tuple(t % 2 for t in x) for x in pts4})
    n3 = len({tuple(t % 3 for t in x) for x in pts4})
    seg = [tuple((y[i] - x[i]) // 2 for i in range(4)) for x in pts4 for y in pts4
           if x < y and all((y[i] - x[i]) % 2 == 0 for i in range(4))]
    check("the control, in rank four: the simplex K of [Aqu, Section 4] has %d lattice points with N_2 = %d and N_3 = %d, its "
          "convex hull contains segments [a, a + 2 v] for vectors v of rank %d, 2 (3 - 2) < 4 (2 + 3 - 1), and N_3 / 3^4 > "
          "N_2 / 2^4" % (len(pts4), n2, n3, rank_of(seg)),
          len(pts4) == 125 and n2 == 15 and n3 == 76 and rank_of(seg) == 4 and 2 * (3 - 2) < 4 * (2 + 3 - 1)
          and n3 * 16 > n2 * 81)
    print()


def det_and_adjugate(V):
    """the determinant of the integer matrix V and the integer matrix W = det(V) V^(-1), by exact elimination"""
    d = len(V)
    A = [[Fraction(V[i][j]) for j in range(d)] + [Fraction(int(i == j)) for j in range(d)] for i in range(d)]
    det = Fraction(1)
    for c in range(d):
        piv = next((i for i in range(c, d) if A[i][c] != 0), None)
        if piv is None:
            return 0, None
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        p = A[c][c]
        A[c] = [x / p for x in A[c]]
        for i in range(d):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][k] - f * A[c][k] for k in range(2 * d)]
    W = [[det * A[i][d + j] for j in range(d)] for i in range(d)]
    return int(det), [[int(x) for x in row] for row in W]


def grid_cells(B, segs, r, moduli):
    """the numbers n_q^i of the proof of Proposition 13.1 for the set B, the segments [a, a + r v] with (a, v) in
    segs and each modulus q in moduli. The points of Y_q^+ in [0, 1)^d are the points theta_q(b + q w) modulo Z^d for b in
    B and w in a set of representatives of Z^d / V Z^d, written with the common denominator 2 d q D, and the cell of such a
    point is the class of V^(-1) (b + q w) modulo Z^d. Returns D and, for each q, N_q(B), the sum of the n_q^i, and the
    n_q^i by cells."""
    d = len(B[0])
    V = [[segs[k][1][i] for k in range(d)] for i in range(d)]
    D, W = det_and_adjugate(V)
    if D < 0:
        D, W = -D, [[-x for x in row] for row in W]

    def mv(x):
        return tuple(sum(W[i][k] * x[k] for k in range(d)) for i in range(d))
    # 2 d p, with p the mean of the midpoints a + (r / 2) v of the segments
    WP = mv(tuple(sum(2 * a[i] + r * v[i] for (a, v) in segs) for i in range(d)))
    reps = {}
    for w in product(range(D), repeat=d):
        reps.setdefault(tuple(x % D for x in mv(w)), w)
        if len(reps) == D:
            break
    Ww = [mv(w) for w in reps.values()]
    Wb = [mv(b) for b in B]
    out = {}
    for q in moduli:
        den = 2 * d * q * D
        cells = {}
        for x in Wb:
            for y in Ww:
                z = tuple(x[i] + q * y[i] for i in range(d))
                cells.setdefault(tuple(t % D for t in z), set()).add(tuple((2 * d * z[i] - WP[i]) % den for i in range(d)))
        nq = len({tuple(t % q for t in b) for b in B})
        out[q] = (nq, sum(len(c) for c in cells.values()), dict((k, len(c)) for k, c in cells.items()))
    return D, out


def grid_segments(B, r):
    """lattice segments [a, a + r v] in B, one for each primitive v in {-2, ..., 2}^d whose first nonzero entry is positive
    and for which there is such a segment, in the order of v"""
    S = set(B)
    d = len(B[0])
    out = []
    for v in product(range(-2, 3), repeat=d):
        if not any(v) or reduce(gcd, (abs(x) for x in v), 0) != 1 or next(x for x in v if x) < 0:
            continue
        for a in B:
            if tuple(a[i] + r * v[i] for i in range(d)) in S:
                out.append((a, v))
                break
    return out


def grid_choice(segs, d, least=2):
    """the first d of the segments, in the order of combinations, with linearly independent vectors and |det V| >= least"""
    for pick in combinations(segs, d):
        D, W = det_and_adjugate([[pick[k][1][i] for k in range(d)] for i in range(d)])
        if abs(D) >= least:
            return list(pick)
    return None


def part5_cells(n2, n3):
    print("PART 5, continued.  The cells of the proof of Proposition 13.1")
    print("  For a set B and d lattice segments [a_i, a_i + r v_i] in B with |det(v_1, ..., v_d)| = D > 1 the program computes "
          "the numbers n_q^i for q = r and q = s.")
    print("  It checks (13.1) for q = r and q = s and the inequalities (13.2).")
    results = {}
    for d, nsets, seed, mlo, mhi, smax in ((2, n2, 20261228, 12, 30, 20), (3, n3, 20261229, 12, 16, 20)):
        pairs = [(r, s) for s in range(3, smax + 1) for r in range(2, s)
                 if s % r != 0 and r * (s - r) >= d * (r + s - gcd(r, s))]
        gen = LCG(seed)
        tests, sums, cellsok, nD = 0, True, True, {}
        reached = set()
        for number in range(1, nsets + 1):
            M = gen.randint(mlo, mhi)
            ineqs = random_inequalities(gen, M, d)
            if d == 2:
                B = [(c[0], y) for c in columns_ineq2(ineqs, M) for y in range(c[1], c[2] + 1)]
            else:
                B = points_ineq(ineqs, (0, 0, 0), (M, M, M))
            if not B:
                continue
            for r in sorted({p[0] for p in pairs}):
                segs = grid_choice(grid_segments(B, r), d, 2 + number % 3)
                if segs is None:
                    continue
                ss = [p[1] for p in pairs if p[0] == r]
                D, res = grid_cells(B, segs, r, [r] + ss)
                nr, tr, cr = res[r]
                sums = sums and tr == D * nr
                for s in ss:
                    ns, ts, cs = res[s]
                    tests += 1
                    reached.add((r, s))
                    nD[D] = nD.get(D, 0) + 1
                    sums = sums and ts == D * ns
                    ok = all(cs.get(k, 0) * r ** d <= cr.get(k, 0) * s ** d for k in set(cr) | set(cs))
                    if not ok:
                        print("  A CELL WITH n_s / s^d > n_r / r^d: d = %d, set number %d, (r, s) = (%d, %d)" % (
                            d, number, r, s))
                    cellsok = cellsok and ok
        print("  rank %d: %d pseudo-random sets of the kind F2 in the boxes {0, ..., M}^%d with %d <= M <= %d, the %d candidate "
              "pairs with s <= %d, r not dividing s and r (s - r) >= %d (r + s - gcd(r, s)), of which %d are reached by a test "
              "(not reached: %s), %d tests, the values of D: %s" % (
                  d, nsets, d, mlo, mhi, len(pairs), smax, d, len(reached), pairs_text(sorted(set(pairs) - reached)) or "none",
                  tests, ", ".join("%d (%d times)" % (k, nD[k]) for k in sorted(nD))))
        check("rank %d: in all %d tests, for %d of the %d candidate pairs, n_q^1 + ... + n_q^D = D N_q for q = r and q = s, and "
              "n_s^i / s^%d <= n_r^i / r^%d for every cell i" % (d, tests, len(reached), len(pairs), d, d),
              tests > 0 and sums and cellsok)
        results[d] = tests
    # the control: the simplex K of [Aqu, Section 4] and the pair (2, 3), where the inequality fails
    pts4 = [x for x in product(range(-1, 7), repeat=4)
            if all(sum(w[i] * x[i] for i in range(4)) >= c for (w, c) in K4)]
    segs = grid_choice(grid_segments(pts4, 2), 4)
    D, res = grid_cells(pts4, segs, 2, (2, 3))
    (n2_, t2, c2), (n3_, t3, c3) = res[2], res[3]
    bad = [k for k in c2 if c3.get(k, 0) * 16 > c2[k] * 81]
    check("the control: for the simplex K of [Aqu, Section 4] in rank four, the segments %s with D = %d, and the pair (2, 3), "
          "the sums are %d = %d * %d and %d = %d * %d, and the inequality n_3^i / 3^4 <= n_2^i / 2^4 fails for %d of the %d "
          "cells" % (", ".join("[%s, %s + 2 %s]" % (a, a, v) for (a, v) in segs), D, t2, D, n2_, t3, D, n3_, len(bad), len(c2)),
          D > 1 and t2 == D * n2_ and t3 == D * n3_ and n2_ == 15 and n3_ == 76 and len(bad) > 0)
    print()


def main():
    part1()
    part2()
    part3()
    part4(30)
    part5(40000, 20000)
    part5_pairs(300, 300)
    part5_cells(12, 6)
    print("ALL CHECKS PASSED (%d checks)" % NCHECK)


if __name__ == "__main__":
    main()
