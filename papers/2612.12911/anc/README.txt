Ancillary file for "The equality cases of the even functional Mahler inequality"
(W. Aquila, December 2026).

check.py tests explicit constants and explicit one-dimensional cases of the paper.
No proof depends on it, and it cannot certify the general statements.

Use Python 3.9 or later (standard library only) and run, in a copy of this directory,

    python3 check.py

Every check is an assertion in exact rational arithmetic. The run takes about a
second and prints exactly these five lines.

PASS part 1: 480 scales, 480 beta bounds and 480 choices of the scale, dimensions 1 to 80
PASS part 2: 768 one-dimensional lifted bodies, 64 and 272 of them with equality in the symmetric Mahler inequality
PASS part 3: 6 values of k, gap log(1 + 1/k) per coordinate
PASS part 4: 60 pairs (n, eps)
PASS

Part 1 (Sections 4 and 5, for the dimensions 1 to 80).
    The identities p + 1 = L + kappa and m = L - kappa and the comparison of L^n
    with (m+1)...(m+n) for six values of m, with equality exactly for n = 1, and
    the failure of that comparison for the scale L = m. At L = 4N^2, 4N^2 + 1/2
    and 100N^2, the inequalities on kappa, N and c used in the proof of Lemma 4,
    the bounds E g_k(Y) <= 2N^k (k = 2 and 4), and the pointwise
    algebraic bounds at sample points. For six choices of the sum of the
    gaps, the choice of the scale in the proof of Theorem 2 and the constant 1536.

Part 2 (Section 3 and the inequality before (7), dimension 1).
    For psi(y) = (|y| - a)_+ and phi(x) = a|x| on [-1, 1], and for the pair with
    the two functions exchanged, with m from 1 to 16, four values of L and six
    values of a. The integral of the m-th power of the radius of the fibres of the
    polar body is compared with (4) and with (6). In the first orientation phi is
    linear on [0, 1], so (6) is also the right side of (5). A negative control
    drops the tail of the integral in (4). The symmetric
    Mahler inequality is tested for each lifted body, and the cases of equality are
    identified (a = 0, and a >= L in the second orientation, where the lifted body
    is a Hanner polytope).

Part 3 (the example at the end of Section 6).
    Given the one-dimensional integral, moment and transport formulas, we check
    the arithmetic giving the gap log(1 + 1/k) in each coordinate.

Part 4 (the remark after Theorem 2).
    For n from 1 to 12 and five values of eps, rational enclosures of
    n int_0^1 r^(n-1) e^(-eps r) dr by partial sums of its alternating series,
    the bound 1 + (eps + eps^2)/(n + 1) for the product divided by 4^n, and the
    fact that the product exceeds 4^n.
