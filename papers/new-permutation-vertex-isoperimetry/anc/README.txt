Ancillary files for "Sharp vertex isoperimetry for permutations under transpositions" (W. Aquila, December 2026).

The program recomputes the finite values quoted in the paper. No proof depends on it,
and it cannot certify any asymptotic statement.

Use Python 3.10 or later (standard library only), Bash with ulimit -v, nice and tee.
Run the following in a writable copy of this directory.

    bash verify.sh

verify.sh runs check.py with python3 -I, at low priority and with a memory limit of
about 6 GB (far more than is used). It writes the output to check.log as well as to the
terminal. The checks use assertions, and the program ends with the line PASS. The run
takes well under a minute. Parts 1 and 2 use exact integer and rational arithmetic. The
two lines marked FLOAT use floating-point probabilities. Part 3 checks small cases and
total masses, then prints numerical estimates. Compare them with the values below.

Conventions. A permutation is a tuple p of 0, ..., n-1, where p[i] is the label of row i.
An exchange swaps two entries. In the star graph only exchanges with row 0 are allowed,
so row 0 is the centre (row 1 of the paper).

check.py

  Part 1, Section 10 of the paper. For n = 2..7 the function exc + sign*(-1)^exc/2
    changes by exactly one along every edge of the transposition graph, its variance is
    (n+1)/12 + (1 - (2^(n-1)/n!)^2)/4, and the signed enumeration of excedances is
    (1-t)^(n-1). For n = 4 the variance is 23/36. A table of 24 integer values gives a
    1-Lipschitz function on the transposition graph of S_4 with variance 95/144. As a
    control, the Lipschitz test rejects a modified table.

  Part 2, Section 9.1. For n = 3..7, deleting the permutations with label 0 at the
    centre of the star graph leaves n-1 components of size (n-1)!. For n = 4, none of the
    134596 sets of six vertices is a vertex bisection (the remaining 18 vertices cannot
    be divided into two sides of nine vertices with no edge between them), and the
    construction of the paper with eight deleted vertices is one. By the bound n b >= 1
    and parity, the vertex bisection width of the star graph on S_4 is 8. As a control,
    the same enumeration finds the balanced separators of size six, of which there are
    four.

  Part 3, Remark 7. The joint law of the excedance count and of the half count Y is
    computed by a recursion over the rows and compared with enumeration for n = 2..7. A
    shifted table is rejected as a control. The bound of Section 4 for the bandwidth of
    the order by (exc, Y), namely V times the largest value of
    Prob(exc = k, Y >= y) + Prob(exc = k+1, Y <= y+1) over the occupied cells, is printed
    in units of V/sqrt(n) for n = 80 and 320. The joint law of the statistics X* and Y*
    of Section 9.4 is computed from hypergeometric probabilities and compared with
    enumeration for n = 3..7, and the corresponding bound for the star order is printed
    for n = 2500 and 10000.

Expected output:

    spread: exc + sign*(-1)^exc/2 has increment 1 on every edge and the stated variance for n = 2..7, n = 4 gives 23/36, a 1-Lipschitz function on S_4 has variance 95/144
    star: the cut leaves n-1 components of size (n-1)! for n = 3..7, n = 4 has no vertex bisection with 6 deleted vertices among 134596 sets and one with 8, balanced separators of size 6 found: 4
    FLOAT bandwidth bound for the order by (exc, Y), in units of V/sqrt(n): n = 80: 1.805, n = 320: 1.615 (limit sqrt(6/pi) = 1.382)
    FLOAT bandwidth bound for the star order, in units of V/sqrt(n): n = 2500: 0.869, n = 10000: 0.834 (limit sqrt(2/pi) = 0.798)
    PASS
