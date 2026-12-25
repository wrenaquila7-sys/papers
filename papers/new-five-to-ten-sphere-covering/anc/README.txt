Ancillary files of "The simplex bound for coverings of spheres of dimensions five to ten" (Wren Aquila, December 2026)

Two programs verify the finite checks of the paper (Lemma 13, and the facts used with it in the proofs of Theorems 1 and 2).
They are independent of each other. The proof in the paper is the run of replay.py. The folder stdlib is a second check which
does not need any library. Numbers such as (13), (14), (20) and Lemma 9 refer to the paper.

1. replay.py   (ball arithmetic, Arb through python-flint)

   Run:       python3 -I -B replay.py          all n = 6, ..., 11, about ten minutes on one core
              python3 -I -B replay.py 6        one value of n
   Needs:     python-flint (tested with 0.9.0, FLINT 3.6.0) and numpy (tested with 2.5.2, used only for exact 64-bit integer
              matrices, with overflow assertions). Tested with Python 3.14.
   Checks, for each n:
     Part 1   Psi_*(1 - k/n^2) < n + k for integers 1 < k < n, numerical checks of the two exact values in Lemma 3,
              the rational bounds -1/2 < cos(theta) < 3/10 for 5/12 <= s <= s_n, and the interval check
              3/10 < (sqrt(5) - 1)/4 = cos(2 pi/5).
     Part 2   the concentration step on bands of s = sin^2 r from 2/5 to s_n: the hypotheses of Lemma 9 and Proposition 10
              with Lambda = Psi_*(s), the constants b_f, the bound (13) on forty intervals of chi and the bound (14).
     Part 3   the inequality (20) of Proposition 12 for every band, every cell of s_M allowed by Part 2 and every interval
              of chi.
   Every inequality is an assertion on balls. The run ends with the line
              ALL INEQUALITIES VERIFIED for n in [6, 7, 8, 9, 10, 11]
   and exit status 0. A failed check raises an AssertionError. Do not run it with python -O.
   The last lines of the output are the table
               n   s_n     R(0)    s - s_M   count gap   margin
               6   17/20   0.2587   0.0061    0.1569      0.6010
               7   87/100  0.3186   0.0067    0.1600      0.5202
               8   89/100  0.3808   0.0073    0.1617      0.4269
               9   9/10    0.4304   0.0078    0.1624      0.3389
              10   91/100  0.4819   0.0082    0.1627      0.2614
              11   23/25   0.5411   0.0088    0.1625      0.0966
   These are floating point prints, rounded to nearest, of the largest bound (13) on 0 <= chi <= 1/40, the largest bound (14),
   the smallest n + k - Psi_*(1 - k/n^2) and the smallest value of the left side of (20) divided by its first two terms.
   The table in Section 7 of the paper gives the same numbers rounded in the safe direction.

2. stdlib/verify.py with the modules iv, orth, exitfun, conc, jets, moments, pattern, final   (Python standard library only)

   Run:       python3 -I -S stdlib/verify.py        all n = 6, ..., 11, about five to ten minutes on one core
              python3 -I -S stdlib/verify.py 6      one value of n
              (the option --nocase2 switches off choice (ii) of Lemma 11. Then the run for n = 11 stops with an AssertionError
              in the band [0.84, 0.86], which shows that choice (ii) is needed there.)
   Needs:     Python 3.8 or later (tested with 3.14), nothing else. The option -S keeps installed packages out.
              Do not run it with python -O, because the checks are assert statements.
   Writes:    patterns_n<n>.json (exact projection data, made on the first run) and runs/verify_n<n>.json (the bounds found)
              in the folder stdlib.
   Checks:    the same statements as replay.py, Parts 1 to 3, with the same bands, cells, references and nodes, in interval
              arithmetic on Python integers (end points at scale 2^-200, every operation rounded outwards). In its log
              "(e:final)" means the inequality (20).
   What each module does:
     iv.py        the interval type, square roots by math.isqrt, pi, arctan and arccos from series with remainder bounds
     orth.py      Q_0(k, a) and N(k, a) from the differential relation in the proof of Lemma 3, by Taylor series around a
                  chain of centres starting at a = 0, with Cauchy estimates for the tails
     exitfun.py   the functions (5) and their derivatives (7) at rational points and on mesh intervals
     conc.py      Part 2
     jets.py      truncated power series with interval coefficients and the closing of Taylor models
     moments.py   the recursion (19), with the base values and their derivatives from the same differential relation
     pattern.py   the projections P_L and P_E applied to products of pairs, by sums over configurations of index pairs,
                  with two choices of the first-slot vector for the cubic terms, which must agree
     final.py     Part 3, with Taylor models of order eight
     verify.py    the driver, Part 1 and the final table
   The run ends with the line
              ALL CHECKS PASSED for n in [6, 7, 8, 9, 10, 11]
   and exit status 0. The last lines of the output are the table
               n   s_n     R(0)    s - s_M   count gap   margin
               6   17/20   0.2585   0.0061    0.1569      0.6019
               7   87/100  0.3182   0.0067    0.1600      0.5209
               8   89/100  0.3802   0.0073    0.1617      0.4275
               9   9/10    0.4294   0.0077    0.1624      0.3509
              10   91/100  0.4812   0.0081    0.1627      0.2633
              11   23/25   0.5400   0.0088    0.1625      0.1640
   with the same meaning as above. The margins differ from those of replay.py because the enclosures on the cells of s_M
   are tighter, most visibly for n = 11.
