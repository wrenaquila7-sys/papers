Ancillary files for The simplex bound for spherical coverings through dimension 39 and in large dimensions
Wren Aquila, December 2026

Use the commands in this file from the anc directory with assertions enabled.
Sections 1 to 7 describe the tests through n = 21 and the uniform estimate.
Sections 8 to 10 describe the extension through n = 40, the intervals
of radii, and supplementary checks. All dimension parameters n denote
the ambient dimension. To check the release files before running, use

    sha256sum -c SHA256SUMS

The first group verifies Lemma 25 (n = 5, ..., 11) and Lemma 26 (n = 12, ..., 21), with
the facts used with them in the proofs of Theorems 1 and 2, and the inequality (19) of Remark 17. For each of the
two lemmas there are two programs. These lemmas use the runs of replay.py (n <= 11) and of arb2/certB.py
(12 <= n <= 21), which use ball arithmetic (Arb through python-flint). The programs in stdlib and stdlib2 are second checks which
need no library. All checks are assert statements or explicit comparisons on balls or intervals, so do not run with
python -O. Tested with Python 3.14, python-flint 0.9.0 (FLINT 3.6.0) and numpy 2.5.2.

  file or folder            n            arithmetic                         what it is
  replay.py                 6, ..., 11   Arb balls                          proof of Lemma 25 for n >= 6
  stdlib/verify.py          6, ..., 11   integer intervals, no library      second check of the same
  n5.py                     5            runs the two programs above        Lemma 25 for n = 5
  arb2/certB.py             12, ..., 21  Arb balls                          proof of Lemma 26
  stdlib2/verify_sn.py      12, ..., 21  integer intervals, no library      second check of the same
  run2.py                   12, ..., 21  -                                  starts the two programs above with the settings of the paper
  ratio.py                  3, ..., 50   Arb balls                          the inequality (19)

NUMBERING. The programs replay.py and stdlib/*.py are unchanged from the earlier version of the paper ("The simplex bound for
coverings of spheres of dimensions five to ten", December 2026), and the programs in arb2 and stdlib2 were written with
the numbering of that version. Numbers of lemmas and equations in their comments, docstrings and log lines are therefore
those of the earlier version. Section 7 below translates them. In this file all numbers are those of the present paper.

1. replay.py   (n = 6, ..., 11, ball arithmetic)

   Run        python3 -I -B replay.py          all n = 6, ..., 11, about ten minutes on one core
              python3 -I -B replay.py 6        one value of n
   Needs      python-flint and numpy (numpy is used only for exact 64-bit integer matrices, with overflow assertions).
   Checks for each n
     Part 1   Psi_*(1 - k/n^2) < n + k for integers 1 < k < n (true for every n by Lemma 6, so not needed for the proofs),
              numerical checks of the two exact values in Lemma 5, the rational bounds -1/2 < cos(theta) < 3/10 for
              5/12 <= s <= s_n, and the interval check 3/10 < (sqrt(5) - 1)/4 = cos(2 pi/5).
     Part 2   the concentration step on bands of s = sin^2 r from 2/5 to s_n, including the hypotheses of Lemma 13 and
              Proposition 14 with Lambda = Psi_*(s), the constants b_f, the bound (16) on forty intervals of chi and
              the bound (17).
     Part 3   the inequality (25) of Proposition 19 for every band, every cell of s_M allowed by Part 2 and every
              interval of chi.
   Every inequality is an assertion on balls. The run ends with the line
              ALL INEQUALITIES VERIFIED for n in [6, 7, 8, 9, 10, 11]
   and exit status 0. A failed check raises an AssertionError.
   The last lines of the output are the table
               n   s_n     R(0)    s - s_M   count gap   margin
               6   17/20   0.2587   0.0061    0.1569      0.6010
               7   87/100  0.3186   0.0067    0.1600      0.5202
               8   89/100  0.3808   0.0073    0.1617      0.4269
               9   9/10    0.4304   0.0078    0.1624      0.3389
              10   91/100  0.4819   0.0082    0.1627      0.2614
              11   23/25   0.5411   0.0088    0.1625      0.0966
   These are floating point prints, rounded to nearest, of the largest bound (16) on 0 <= chi <= 1/40, the largest bound
   (17), the smallest n + k - Psi_*(1 - k/n^2) and the smallest value of the left side of (25) divided by its first
   two terms. The first table in Section 9 of the paper gives the same numbers rounded in the safe direction.

2. stdlib/verify.py with the modules iv, orth, exitfun, conc, jets, moments, pattern, final   (n = 6, ..., 11, standard library only)

   Run        python3 -I -S stdlib/verify.py        all n = 6, ..., 11, about five to ten minutes on one core
              python3 -I -S stdlib/verify.py 6      one value of n
              (the option --nocase2 switches off choice (ii) of Lemma 18. Then the run for n = 11 stops with an
              AssertionError in the band [0.84, 0.86], which shows that choice (ii) is needed there.)
   Needs      Python 3.8 or later, nothing else. The option -S keeps installed packages out.
   Writes     patterns_n<n>.json (exact projection data, made on the first run) and runs/verify_n<n>.json (the bounds found)
              in the folder stdlib.
   Checks     the same statements as replay.py, Parts 1 to 3, with the same bands, mesh widths, reference grids and nodes, in interval
              arithmetic on Python integers (end points at scale 2^-200, every operation rounded outwards). In its log
              "(e:final)" means the inequality (25).
   Modules
     iv.py        the interval type, square roots by math.isqrt, pi, arctan and arccos from series with remainder bounds
     orth.py      Q_0(k, a) and N(k, a) from the differential relation in the proof of Lemma 5, by Taylor series
                  around a chain of centres starting at a = 0, with Cauchy estimates for the tails
     exitfun.py   the functions (6) and their derivatives (8) at rational points and on mesh intervals
     conc.py      Part 2
     jets.py      truncated power series with interval coefficients and the closing of Taylor models
     moments.py   the recursion (24), with the base values and their derivatives from the same differential relation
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

3. n5.py   (n = 5, the sphere S^4, the local comparison of Theorem 2 for sin^2 r <= 22/25)

   Run        python3 -I -B n5.py arb         with replay.py, about twenty seconds on one core
              python3 -I -S n5.py stdlib      with stdlib/verify.py, about half a minute on one core
   The two programs are imported unchanged. n5.py adds an entry for n = 5 to their table CONFIG, sets the first band end
   S_LO, and runs each program on both intervals below.
              bands of width 1/40 from s = 2/5 to 7/8        mesh 1/1000, 2000 cells of s per unit, cells of s_M of width 1/200
              bands of width 1/1000 from s = 7/8 to 22/25    mesh 1/4000, 8000 cells of s per unit, cells of s_M of width 1/1600
   Only choice (i) of Lemma 18 is used. Parts 1 to 3 are those of sections 1 and 2 above. Each of the two runs ends
   with a line "PASS n = 5: ...", and the last line is
              ALL INEQUALITIES VERIFIED for n = 5 and 2/5 <= s <= 22/25 (arb)        (or (stdlib))
   The lines "PASS" of the runs (floating point prints, rounded to nearest):
              (arb) PASS n = 5: largest R(0) 0.2454, largest s - s_M 0.0062, smallest margin 0.2333 of the leading term
              (arb) PASS n = 5: largest R(0) 0.2767, largest s - s_M 0.0075, smallest margin 0.0124 of the leading term
              (stdlib) PASS n = 5: largest R(0) 0.2438, largest s - s_M 0.0061, smallest count gap 0.1509, smallest margin 0.2440
              (stdlib) PASS n = 5: largest R(0) 0.2764, largest s - s_M 0.0075, smallest count gap 0.1509, smallest margin 0.0140

4. arb2/certB.py with the modules core, interp, combi, conc, part2, part3, part3b, minorant, case2   (n = 12, ..., 21, ball arithmetic)

   Run        python3 run2.py arb 12         one value of n, with the settings of the paper (between three and eleven
                                             minutes on one core, depending on n)
              python3 run2.py arb            all n = 12, ..., 21
   run2.py only starts   python -I -B arb2/certB.py n 2/5 s_n <options>   with the interpreter that runs it. The options are
   in run2.py, with bands of width 1/100 up to s = 4/5 (n <= 18) or 3/4 (n >= 19) and of width 1/200 or 1/400 beyond, groups of
   16, 4 or 2 cells of s_M, cells of s of width 1/4000 or 1/8000, references j/400, j/1000 or j/2000, 40 or 80 intervals
   of chi, each halved in Part 3.
   Needs      python-flint and numpy (numpy for exact 64-bit integer matrices, with overflow assertions, and for the floating
              point choice of the references and of the pair (p, q)).
   Checks for the given n
     Part 1   Psi_*(1 - 1/n) = 2n numerically, Psi_*(1 - k/n^2) < n + k for integers 1 < k < n, the rational bounds
              -1/2 < cos(theta) < 3/10 for 5/12 <= s <= s_n, and the endpoint test s_n >= 1 - 1/n or
              Psi_*(s_n) < 2n+1. The listed s_n all satisfy s_n > 1 - 1/n.
     pairs    48 pairs (p, q) with q = j/288 are proved admissible in the sense of Lemma 20 (minorant.py).
     Part 2   the concentration step as in section 1, on the bands from 2/5 to s_n (conc.py, part2.py).
     Part 3   the inequality (33) of Proposition 24 for every band, every cell of s_M of width 1/3200 allowed by
              Part 2 and every interval of chi, with one of the 48 pairs for each box (part3.py, part3b.py).
   Modules
     core.py      moments of regular Gaussian weights over the positive orthant and over the orthants with one negative
                  coordinate, as trapezoidal sums of one-dimensional integrals with error bounds
     interp.py    polynomial interpolation on eight nodes with a Cauchy remainder, and enclosures of quotients on a cell
     combi.py     exact data for the 15 multigraphs of Lemma 21 with their multiplicities and the coefficients of
                  gamma_sigma, the projections P_L and P_E applied to products of pairs
     conc.py      the functions (6) on a mesh and the constants b_f for a reference
     part2.py     Part 2: Psi_* on cells of s, the bounds (16) and (17) on each band
     part3.py     the ranges of Lemma 22, the weights omega_k, the sum (32)
     part3b.py    Part 3: the terms of (33) on cells of s_M, the weights w_k for a group of cells
     minorant.py  the table of admissible pairs and its proof
     case2.py     choice (ii) of Lemma 18 for the sums over multigraphs (option --case2, not used in the runs of the paper)
     certB.py     the driver and Part 1
   Options of certB.py which the runs of the paper do not use (--old, --tensor, --mink, --demand, --second, --only2, --case2,
   --soft) select other bounds or let a run continue after a failed box. With the settings of run2.py a failed box ends the
   run with the message NOT VERIFIED and exit status 1.
   A successful run ends with the lines
               n = 12: largest R(0) ..., largest s - s_M ..., smallest margin ... of D W^2/2, failing chi-cells 0 (... s)
              ALL INEQUALITIES VERIFIED (certificate B) for n = 12, s in [2/5, 23/25]
   and exit status 0. Here R(0) is the largest bound (16) on the first interval of chi, "s - s_M" the largest bound (17),
   and the margin is the smallest value of the left side of (33) divided by the first two terms of (25), which the
   log calls D W^2/2. These are floating point prints, rounded to nearest. The second table in Section 9 of the paper
   gives them rounded in the safe direction. The inequality signs next to rounded decimals in the
   logs indicate the sense of the underlying ball tests. The printed numbers are rounded to nearest and may differ
   from outward bounds in the last place. The summary lines of the ten runs, without their times:
               n = 12: largest R(0) 0.5834, largest s - s_M 0.0090, smallest margin 0.4732 of D W^2/2, failing chi-cells 0
               n = 13: largest R(0) 0.6414, largest s - s_M 0.0096, smallest margin 0.4501 of D W^2/2, failing chi-cells 0
               n = 14: largest R(0) 0.7011, largest s - s_M 0.0102, smallest margin 0.4274 of D W^2/2, failing chi-cells 0
               n = 15: largest R(0) 0.7605, largest s - s_M 0.0108, smallest margin 0.3967 of D W^2/2, failing chi-cells 0
               n = 16: largest R(0) 0.8229, largest s - s_M 0.0113, smallest margin 0.3542 of D W^2/2, failing chi-cells 0
               n = 17: largest R(0) 0.8892, largest s - s_M 0.0119, smallest margin 0.2789 of D W^2/2, failing chi-cells 0
               n = 18: largest R(0) 0.9582, largest s - s_M 0.0123, smallest margin 0.1759 of D W^2/2, failing chi-cells 0
               n = 19: largest R(0) 0.9833, largest s - s_M 0.0121, smallest margin 0.2228 of D W^2/2, failing chi-cells 0
               n = 20: largest R(0) 1.0496, largest s - s_M 0.0124, smallest margin 0.1236 of D W^2/2, failing chi-cells 0
               n = 21: largest R(0) 1.1108, largest s - s_M 0.0128, smallest margin 0.0156 of D W^2/2, failing chi-cells 0

5. stdlib2/verify_sn.py with the modules iv, fast, orth, orth2, exitfun, conc_paper, conc2, jets, moments, mom, pattern, graph4,
   minor, part3   (n = 12, ..., 21, standard library only)

   Run        python3 run2.py stdlib 12      one value of n, with the settings of the paper (between four and ten minutes
                                             on one core, depending on n)
              python3 run2.py stdlib         all n = 12, ..., 21
   run2.py only starts   python -I -S -B stdlib2/verify_sn.py n 2/5 s_n <options>   and makes the folder pat.
   Needs      Python 3.8 or later, nothing else.
   Writes     pat/patterns_n<n>.json (exact projection data, made on the first run for each n).
   Checks     the same statements as arb2/certB.py, with the same bands, s_M mesh width, nominal group sizes and ranges, in interval
              arithmetic on Python integers (end points at scale 2^-200, every operation rounded outwards). It differs in
              the admissible pairs (97 rational minorants derived from tangents of the function F of Lemma 20, each proved from exact rational
              bounds, minor.py), in the nodes of the weights (those of replay.py), in the moments (the recursion (24) with
              Taylor models of order eight, mom.py and part3.py) and in the cells of s and the references of Part 2, which are
              finer in the narrow bands. Part 1 also checks Psi_*(1 - 1/n^2) = n + 1 numerically and 3/10 < (sqrt(5) - 1)/4.
              The files iv, orth, exitfun, jets, moments and pattern are those of the folder stdlib, and conc_paper.py is
              stdlib/conc.py.
   Options    --pairs=off uses the pair (1/2, 1/6) only. Then n = 12 and n = 13 still pass and n = 14 fails in the band
              [0.40, 0.41] (Section 10.2 of the paper).
   The start of each run prints three self-tests (interval operations, the pairs with perturbed pairs which must be refused,
   and the expansion of Lemma 21 in exact integers for n = 4, 5). A successful run ends with a line which begins
               n = 12: ALL INEQUALITIES VERIFIED on [2/5, 23/25]
   and goes on with the number of boxes checked, the largest R(0) and s - s_M, the smallest count gap and the smallest
   margin with its place, followed by the line
               the bands cover [2/5, 23/25] and 23/25 > 1 - 1/12
   and exit status 0. A run with a failed box ends with a line which contains REFUSED and with exit status 1. The numbers
   in the summary lines of the ten runs (floating point prints, rounded to nearest, with the meaning of section 4
   except that the margin uses the leading term at the midpoint of the s_M cell and is diagnostic):
               n    boxes     R(0)     s - s_M   count gap   margin   band of the smallest margin
              12    232160   0.5769   0.00889   0.162197    0.4843   [0.4000, 0.4100]
              13    240080   0.6326   0.00947   0.161704    0.4593   [0.4000, 0.4100]
              14    247920   0.6899   0.01006   0.161112    0.4366   [0.4000, 0.4100]
              15    255040   0.7478   0.01061   0.160454    0.4167   [0.4000, 0.4100]
              16    262400   0.8053   0.01116   0.159755    0.3794   [0.7900, 0.8000]
              17    268640   0.8657   0.01169   0.159031    0.3326   [0.8650, 0.8700]
              18    275360   0.9280   0.01217   0.158294    0.2602   [0.8800, 0.8850]
              19    384400   0.9927   0.01200   0.157550    0.2219   [0.8850, 0.8875]
              20    394880   1.0589   0.01241   0.156808    0.1283   [0.8925, 0.8950]
              21    405280   1.1323   0.01280   0.156070    0.0112   [0.9050, 0.9075]

6. ratio.py   (the inequality (19) giving n psi(c_0) > 0.9904 Psi_*(s) for 3 <= n <= 50 and 1/2 <= s <= 1 - 1/n)

   Run        python3 -I -B ratio.py 3 50      first and last n, under a minute on one core
   Needs      python-flint.
   Checks     for each n the interval of the root c_0 which corresponds to 1/2 <= s <= 1 - 1/n is covered by intervals [l, r]
              with 10000 n psi(l) > 9904 Psi_*(a(r)) on balls, where a(c) = c/(n H(c) - (n-1) c) is the inner product of the
              regular simplex. The docstring of the file describes the method.
   Each n prints one line "PASS .9904 n J ... c up to ... leaves ... smallest sampled ratio (diagnostic) (ratio, c)". The
   number after "leaves" is the number of intervals accepted. A failed check raises an AssertionError. For n = 3, ..., 50
   the run accepts 184443 intervals in all, and the smallest of the floating point diagnostics is 0.99045.

7. Numbering of the earlier version (left) and of the present paper (right), for the comments and log lines of the programs

     Theorem 1 -> Theorem 1              (1) -> (1)        (11) -> (14)      Section 2 -> Section 2
     Theorem 2 -> Theorem 2              (2) -> (3)        (12) -> (15)      Section 3 -> Section 3
     Lemma 3 -> Lemma 5                  (3) -> (4)        (13) -> (16)      Section 4 -> Section 4
     Lemma 4 -> Lemma 7                  (4) -> (5)        (14) -> (17)      Section 5 -> Section 6
     Lemma 5 -> Lemma 8                  (5) -> (6)        (15) -> (20)      Section 6 -> Section 8
     Lemma 6 -> Lemma 9                  (6) -> (7)        (16) -> (21)      Section 7 -> Section 9
     Lemma 7 -> Lemma 10                 (7) -> (8)        (17) -> (22)      Section 8 -> Section 10
     Lemma 8 -> Lemma 12                 (8) -> (9)        (18) -> (23)
     Lemma 9 -> Lemma 13                 (9) -> (11)       (19) -> (24)
     Proposition 10 -> Proposition 14    (10) -> (12)      (20) -> (25)
     Lemma 11 -> Lemma 18
     Proposition 12 -> Proposition 19
     Lemma 13 -> Lemma 25
   The first sentence of the earlier Lemma 13, on Psi_*(1 - k/n^2) < n + k, is now Lemma 6.
   In arb2 and stdlib2 the inequality with the remainder on S_1 kept, called "the final inequality" or (*), is (33) of
   the present paper, and "D W^2/2" or "the old leading term" is the sum of the first two terms of (25). The lemma on the
   ranges of the graph sums is Lemma 22.

8. The finite extension, Section 14, Lemma 30

   The proof uses integer intervals and rational arithmetic. Use Python 3.10
   or later with the standard library. Keep assertions enabled. All commands
   below start in anc. The first two checks use the supplied data files.

       python3 -I -S -B extended/run.py audit
       python3 -I -S -B extended/check_input.py

   The audit reads the 24 terminal records in extended/records. It checks
   the requested intervals and the settings printed in each header.
   The header gives defaults for band width, s_M cell width, jet order
   and group size. See extended/solver/verify_ext.py for the actual zone
   schedule. A fresh run prints the command, including the series order
   and any changes to the stopping defaults. The audit checks band counts,
   terminal endpoints on the grid of step 1/1600, margin signs, each
   recorded refusal, the union after discarding whole refused bands and
   all joins in Lemma 30.
   The result is 812 accepted bands including overlaps and 1278364 terminal
   tests including the refused bands. Omitting any one of the five replacement
   runs must leave a gap. The audit alone does not repeat the numerical proof.

   check_input.py checks the quadratic data and recovers each of the
   196 scaled cubic projection entries by forward differences at 6 using
   n = 6 through 20. It checks the tables through n = 40. For a separate
   test of all entries by direct integer contractions, with NumPy, use

       python3 -B extended/direct_tables.py

   This last test uses incidence matrices, avoiding interpolation. It also
   verifies that changing the denominator is detected. The tables in
   extended/pat are included. The generator solver/pattern_interp.py uses
   direct tables through 24 and writes only missing higher tables specified
   by dimension arguments. For example, in a fresh copy containing the
   direct tables through 24, the following regenerates the rest.

       python3 -I -S -B extended/solver/pattern_interp.py $(seq 25 40)

   For a complete recomputation of all 24 records, allow several hours
   on one core and use

       python3 -I -S -B extended/run.py all

   For selected runs one may instead give their names, for instance

       python3 -I -S -B extended/run.py A22 P31

   The driver prints the arguments and fresh output, checks it, and
   uses the supplied records for unselected runs. It leaves the records
   unchanged. The final line gives the number of runs recomputed. The
   driver accepts just the expected return status from each invocation.
   Running the inner verifier directly on a partially successful range
   can return failure, as the five specified terminal refusals require.

       A22 A23 A24 A25 E26 A27 E28 E29 E30     n = 22 through 30
       B31 P31 C32                             n = 31 and 32
       C33 D33 C34 D34 P34 F34                 n = 33 and 34
       R35 R36 R37 R38 R39 R40                 n = 35 through 40

   B31, C33, C34, D34, P34 each refuse one terminal band. P31, D33,
   D34, P34, F34 supply the respective replacements. Intermediate
   subdivisions accepted only through their children do not count twice.
   Each run also tests 97 minorants, rejects 194 invalid perturbations
   with witnesses and checks the graph counts and a nonzero-sum control.

   solver/verify_ext.py assembles the concentration and expansion tests.
   conc3.py and boot.py bound the exit range and edge norm. orth3.py
   encloses the Schlaefli series. jets.py, mom.py and moments.py compute
   the Taylor enclosures. graph3.py and graph4.py form the graph sums.
   part4.py bounds the cubic and quartic terms on the same rectangles.
   The printed margins are diagnostics. The normaliser ol is required
   to be positive in the verifier. For n = 22 through 30 a separate
   check of every relevant midpoint of the earlier records is available.

       for n in $(seq 22 30)
       do
           python3 -I -S -B extended/check_ol.py "$n" || exit 1
       done

   This reconstructs both old quadratic coefficients at order zero.
   They are independent of the higher terms of the jets. The checked
   range covers displacements through .049, above the recorded values
   below .048. For n = 26 this check uses series order 260.

9. The intervals of radii, Sections 15 to 17

   The driver requires Python 3.10 or later with the standard library and
   g++ with C++17. It uses a temporary build directory. Use IEEE binary64
   arithmetic, round to nearest, gradual underflow, and extended precision
   with at least 64 significand bits for the last residual test. The
   programs have been tested on x86-64 Linux. The compilation flags are
   -O3 -std=c++17 -ffp-contract=off -fno-fast-math. Do not define NDEBUG.
   To run all four certificates in sequence use

       python3 -I -S -B angular/run.py

   The output for all four is in angular/results.txt. The FAIL lines
   there occur in the deliberate negative tests. Acceptance uses the
   interval comparisons and the expected exit statuses, independently
   of the number of digits in the printed diagnostics.

   Each certificate can also be run on its own.

       python3 -I -S -B angular/run.py left
       python3 -I -S -B angular/run.py calib
       python3 -I -S -B angular/run.py wider
       python3 -I -S -B angular/run.py reach

   left checks the coefficient inequalities of Section 15, including
   (L10), on 18 strips in s and 1/n, with subdivision in nQ. It must
   detect multiplying the volume cost by eight.

   calib, wider, reach correspond to strips I, II, III of Lemma 31.
   The coefficient data in each coef.h are part of the proof. For each
   strip the driver runs the following checks, in order.

       bounds.py     rational bounds on analytic remainders and amplification
       res.cpp       seven residuals at the cosine nodes, res80.cpp for III
       basic.cpp     moment and derivative bounds, reference and divided expectation
       tails.cpp     affine bound for B and both tail estimates
       price2.cpp    divided differences on the middle interval, price3.cpp for II, III
       count.cpp     regular count at the corresponding upper endpoint
       endpoint.cpp  the stronger count 36.1286 for III on 50000 intervals

   The last calculation is in reach only. The lower endpoint of the
   computed enclosure exceeds 36.12863080. A test at 37 must fail.
   The printed grid arguments for res, basic, tails and price are also
   available in the tasks table in angular/run.py. The last two arguments
   for price give the sampling stride and extra subdivision depth.
   The main tests use stride one.

   The calib/basic.cpp check encloses the minimum of G_0 at zero.
   As a control it counts boxes touching R = 1 where taking only
   endpoint values misses 1. On the supplied grid there are 16 such
   boxes including 8 leaves. Every actual enclosure crossing zero
   is required to contain 1.

   The altered residual and middle tests must give REFUSED, with a nonzero
   exit status. Each must first pass on the same grid without the change.
   The driver adds .001 to the linear coefficient of C in the residual
   test, and subtracts 2 from its constant coefficient for the middle
   interval. matched_tail.cpp tests the same parameter box with the row
   coefficient divided by ten, requiring success before the change and
   failure of that inequality afterwards. The driver reports PASS
   including controls only if all of these conditions hold.

10. Supplementary checks

   These check identities and numerical estimates of the analytic
   arguments. The proofs of Theorem A and Lemma 32 are in the paper.
   They do not rely on numerical integration or floating point diagnostics.

       python3 -B checks/check_effective.py
       python3 -B checks/check_left_moments.py
       python3 -B checks/check_calibration.py
       python3 -I -S -B checks/check_reach.py
       python3 -I -S -B checks/check_strips.py
       python3 -I -S -B checks/check_4000.py

   The first three use, between them, SymPy, mpmath, NumPy and SciPy.
   The last three use only the Python standard library. Versions used
   for the supplementary checks are SymPy 1.14.0, mpmath 1.3.0,
   NumPy 2.5.2 and SciPy 1.18.0.

   check_effective.py tests derivatives, the lower endpoint calculation,
   the conditional identities (E17) and the exponent bounds. It includes
   floating point diagnostics. Use the assertions for pass or failure.
   check_left_moments.py tests weighted moments and exact permutation sums
   including a sign control. check_calibration.py checks the Jacobian,
   recurrences, shifts, square and constants on strips I and II.
   check_reach.py tests the constants for III including the loss budget.
   check_strips.py checks the three columns of constants, including the
   strict loss budgets, the positive tails, all 21 grid maxima in
   angular/results.txt with rounding allowances, the propagation of (C16)
   through the two constant corrections, and the joins of Section 19.
   check_4000.py checks the scalar estimates of Section 18 with rational
   bounds, including a smaller tolerance and a reduced gain as controls.

