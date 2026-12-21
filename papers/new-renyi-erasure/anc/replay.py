"""Exact enumeration of the short cyclic trace words in Sections 5 to 7.

Run with Python 3.8 or later. Only the standard library is used.
The argument in the paper is independent of this program.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path

text = "".join((Path(__file__).resolve().parents[1] / "main.tex")
               .read_text(encoding="ascii").split())


def require(condition, description):
    if not condition:
        raise ValueError(description)


def displayed(formula):
    require(formula in text, "Missing or different formula in main.tex " + formula)


def frac(x):
    def field(n):
        return str(n) if n < 10 else "{" + str(n) + "}"
    return r"\tfrac" + field(x.numerator) + field(x.denominator)


def distribution(p, n):
    """Group the words by cyclic rotations without reflection."""
    words = Counter()
    for positions in combinations(range(p), n):
        word = tuple(int(i in positions) for i in range(p))
        representative = min(word[j:] + word[:j] for j in range(p))
        words[representative] += 1
    require(sum(words.values()) == comb(p, n), "Word count")
    if min(n, p - n) <= 1:
        require(len(words) == 1, "Singleton orbit")
        return [Q(1)]
    letter = 1 if n == 2 else 0
    counts = {}
    for word, count in words.items():
        i, j = (i for i in range(p) if word[i] == letter)
        gap = min(j - i - 1, p - j + i - 1)
        require(gap not in counts, "Gap does not determine an orbit")
        counts[gap] = count
    return [Q(counts[g], comb(p, n)) for g in range(len(counts))]


def covariance(probs):
    # Differences are measured from the zero-gap orbit.
    return [[v * (int(i == j) - w) for j, w in enumerate(probs[1:])]
            for i, v in enumerate(probs[1:])]


weights = {}
remainders = {}
for p in range(2, 7):
    counts = {n: comb(p, n) for n in range(2, p + 1, 2)}
    c = sum(counts.values())
    require(c == 2 ** (p - 1) - 1, "Even word total")
    weights[p] = Q(counts[2], c)
    remainders[p] = weights[p] * (1 - weights[p])
    for n in counts:
        law = distribution(p, n)
        if len(law) > 1:
            require(law == [Q(2, p - 1)] * ((p - 1) // 2)
                    + ([Q(1, p - 1)] if p % 2 == 0 else []),
                    "Marked gap distribution")
    print("order", p, "first weight", weights[p], "remainder", remainders[p])

c4 = covariance(distribution(4, 2))[0][0]
commutator = comb(4, 2) * c4 / 4
# Four of the six words have trace u and two have trace v_*.
k4 = [comb(4, 2) * x for x in distribution(4, 2)]
g = k4[1]
displayed(str(k4[0]) + "uu'+" + str(g) + "v_*v_*'-"
          + frac(g * g / comb(4, 2)) + "(" + str(k4[0] / g) + "u+v_*)("
          + str(k4[0] / g) + "u'+v_*')")
displayed(frac(comb(4, 2) * c4) + "(u-v_*)(u'-v_*')")
displayed(frac(commutator) + r"\|[A,D]\|_2^2\|[B,E]\|_2^2")
require(commutator.numerator == 1, "Quartic commutator coefficient")
displayed(r"$\mathcalL_4=\|[P,Q]\|_2^2\|[R,L]\|_2^2/"
          + str(commutator.denominator) + "$")
displayed(r"\Delta_4=" + frac(remainders[4]) + "d_4(A,D)d_4(B,E)"
          + "+" + frac(weights[4] * c4) + "(u-v_*)(u'-v_*')")

c5 = covariance(distribution(5, 2))[0][0]
require(covariance(distribution(5, 3)) == [[c5]], "Interchange of letters")
require(c5.numerator == 1, "Fifth-order covariance")
displayed("$hh'/" + str(c5.denominator) + "$")
displayed("$w_2=" + str(weights[5]) + "$")
displayed("$w_4=" + str(1 - weights[5]) + "$")
displayed(r"\Delta_5=" + frac(weights[5] * c5) + "hh'"
          + "+" + frac(remainders[5]) + "d_5(A,D)d_5(B,E)")
displayed(r"\mathcalL_5(P,Q,R,L)=" + frac(comb(5, 2) * c5)
          + r"\big(e(P,Q)e(R,L)+e(Q,P)e(L,R)\big)")

law6 = distribution(6, 2)
c6 = covariance(law6)
require(covariance(distribution(6, 4)) == c6, "Two compositions at six")
K = [[25 * entry for entry in row] for row in c6]
require(K == [[6, -2], [-2, 4]], "Sixth-order covariance")
# Each pair of orbits contributes the product of its two probabilities
# times the two trace differences. Multiply by 25 for the five gaps.
ab, ac, bc = (25 * x * y for x, y in combinations(law6, 2))
require([[ab + bc, -bc], [-bc, ac + bc]] == K, "Paired differences")
displayed(r"25\operatorname{Cov}(u,u')&=" + str(ab) + "hh'+"
          + str(ac) + r"\ell\ell'+" + str(bc) + r"(\ell-h)(\ell'-h')\\")
displayed(r"&=6hh'+4\ell\ell'-2(\ellh'+h\ell')\ge0.")
# The least b with (s+t)^2 <= b(s^2+st+t^2) is forced by s=t.
b = Q(4, 3)
require(2 * (b - 1) == 2 - b, "Square residual")
displayed(r"0\le\ell\le4h/3")
low = min(K[0][0] + K[0][1] * x + K[1][0] * y + K[1][1] * x * y
          for x, y in product([Q(0), b], repeat=2))
displayed("$" + str(low) + "$,byevaluating")
displayed("atsixwithcoefficient$" + str(remainders[6]) + "$")
print("minimum of the rescaled bilinear form", low)

