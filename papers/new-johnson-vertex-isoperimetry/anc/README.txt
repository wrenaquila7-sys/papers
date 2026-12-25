Ancillary files for "Sharp asymptotics for vertex isoperimetry in Johnson graphs" (W. Aquila, December 2026).

The program recomputes the finite values quoted in the paper. No proof depends on it,
and it cannot certify any asymptotic statement.

Use Python 3.10 or later (standard library only), Bash with ulimit -v, nice and tee.
Run the following in a writable copy of this directory.

    bash verify.sh

verify.sh runs check.py with python3 -I, at low priority and with a memory limit of
about 6 GB (far more than is used). It writes the output to check.log as well as to the
terminal. Every check is an assertion, and the program ends with the line PASS. The run
takes well under a minute. Parts 1 and 2 use exact integer and rational
arithmetic. The four lines marked FLOAT use floating-point values of the Gaussian
profile I(a) and normal quantiles, with logarithms for threshold selection.

check.py

  Part 1, Section 1.6 of the paper. In J(12,6) the initial segments of size 28 of the
    order of Section 1.1 are the top level of the half count, the 18 sets of the next
    level with quarter count 2, and any 9 of the 18 sets with quarter count 3. For all
    48620 choices the closed neighbourhood is computed. Its size ranges from 253 to
    262. The 28 six-subsets of an eight-set have 252 closed neighbours.

  Part 2, Remark 31. The expression of Theorem 4 of Fabila-Monroy, Gomez-Galicia,
    Hernandez-Cruz and Trujillo-Negrete (arXiv:2402.17962v3) is evaluated. As a control
    it equals the exact treewidth of J(n,2) given in Theorem 3 of that paper for
    n = 4..60. Its simplified form when k divides n is checked on 121 pairs (n,k), and
    its value at J(8,4) is 43. For six small slices and every q, all k-sets with
    exactly one element in [q] lie in the bag indexed by {q, n-k+2, ..., n-1} of the
    path decomposition of Section 4 of that paper. The full bag has (q-1)(k-1)
    further members. For J(28,14) and J(40,20) the width
    of the decomposition by two consecutive levels of the half count, the Theorem 4
    expression and the size of that bag are computed. The limits at fixed rank are
    compared exactly for k = 15..399.

  Part 3, Remark 23. On J(20000,10000) the outer boundary of a half threshold
    {Y >= k} is the level k-1. For the first thresholds of small and of large density
    with log(1/rho)/r above 0.001 and 0.01, the ratio of s times the boundary density
    to 2 I(a) is printed, with Phi^-1(1-rho)/s, which is asymptotic to
    sqrt(2 log(1/rho))/s, for comparison.

Expected output:

    J(12,6), size 28: segments of the order 48620 closed neighbourhoods from 253 to 262 six-subsets of an eight-set 252
    Theorem 4 expression: k = 2 control for n = 4..60, simplified form on 121 pairs, value 43 at J(8,4)
    lexicographic bags checked 45
    J(28,14): two-level width 20796632, Theorem 4 expression 21091711, bag 20801213
    J(40,20): two-level width 62345341135, Theorem 4 expression 71346571456, bag 70690527619
    fixed rank: pair limit below (1-1/k)^(k-1) for k = 16..399, not for k = 15
    FLOAT J(20000,10000) threshold at level 5139 (small density): ratio 1.058, Phi^-1(1-rho)/s = 0.055
    FLOAT J(20000,10000) threshold at level 4862 (large density): ratio 0.947, Phi^-1(1-rho)/s = 0.055
    FLOAT J(20000,10000) threshold at level 5492 (small density): ratio 1.229, Phi^-1(1-rho)/s = 0.197
    FLOAT J(20000,10000) threshold at level 4509 (large density): ratio 0.828, Phi^-1(1-rho)/s = 0.197
    PASS
