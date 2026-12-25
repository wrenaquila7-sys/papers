Ancillary files for "Improving the simplex bound for ball coverings in dimensions four to twenty"
(W. Aquila, December 2026).

Requirements: Python 3.9 or later, standard library only. No input file is read and nothing is
downloaded. The reference run used Python 3.14. Both programs refuse to run with -O, because every
check is an assertion.

Files

verify.py       The scalar checks of Sections 3 to 7 of the paper.
bounds.csv      The expected standard output of verify.py.
stderr.txt      The expected standard error of verify.py.
crossover.py    The comparison in the remark on the asymptotic bound (Remark 4).
README.txt      This file.

How to run

In a copy of this directory:

    python3 -I -B verify.py > out.csv 2> out.txt
    cmp out.csv bounds.csv
    cmp out.txt stderr.txt
    python3 -I -B crossover.py

The paper's command, python3 -I -B anc/verify.py from the directory that contains anc/, gives the
same output. verify.py takes a few seconds and crossover.py less than a second. Both end with exit
code 0. A failed check stops the program with an error message and a nonzero exit code.

verify.py

All arithmetic is exact rational arithmetic on intervals with outward rounding. For each dimension
d from 4 to 20 the program
  - encloses E_d, P_d, L_d and d_*(d) (Lemma 4 and Corollary 1) and proves that L_d lies strictly
    between two consecutive integers,
  - encloses alpha, beta, the two gaps and the relative gain of Section 3, and checks that beta <
    1 + alpha, that C_d exceeds both gaps and that the gain exceeds gamma_d,
  - computes the Jensen lower bounds for kappa_V and kappa_W (Proposition 4) and checks that K_1(d)
    does not exceed them,
  - bounds J from below and checks the hypotheses of Proposition 5,
  - checks that the entries of Table 1 are the stated truncations and two-digit roundings.
It also checks the scalar facts of Lemma 5, the finite scalar facts of Proposition 6 (d = 21, and
21 <= d <= 40 for the ratio bounds, whose monotonicity in d is proved in the paper), and the
decimals quoted in Theorem 1, in Section 6 and in the remarks (lines PRINTED on standard error).

Standard output is a table with the columns d, quantity, lower, upper. Each row brackets one
quantity between two decimals with 20 significant digits. A quantity whose name ends in _lower is
a certified lower bound, not an enclosure: the two decimals bracket the certificate, and the true
value can be larger. The row names are

    pi, E0, P_d, floor_L, frac_L, linear_factor_F, L, eps_a (= 1 - a), eps_b (= b - 1),
    qm1 (= q - 1), rm1 (= r - 1), alpha, beta, gap_q, gap_r, gain, dstar, bound,
    bound_minus_dstar, kappa_V_lower, kappa_W_lower, K1_stated, C_stated, tau, gamma_stated,
    J_d_lower, J_x_tau_lower, x_tau, case1_lower, case2_lower, taylor_remainder_bound,
    case2_needed.

Here linear_factor_F is the factor F_d of Remark 4, bound is d_*(d) times one plus the gain,
case1_lower and case2_lower are the certified left sides of the two conditions of Proposition 5,
and case2_needed is the right side of the second one. The rows x_tau and case1_lower occur only
for d = 4, where tau < d(d-1).

Standard error has 17 lines PASS, 6 lines PRINTED, 6 lines CONTROL and 5 lines HIGH. Every decimal
on it is rounded in the direction that keeps the statement true. The controls are described in
Section 6 of the paper. Each control must come out as stated, otherwise the program stops. In
particular a refusal must be for the expected reason.

crossover.py

It proves that F_d = d_*(d)/((d+1)(1+3/d)^(-d/2)) is larger than 1.00001 for every integer d from
10000 to 49986 and smaller than 1.00001 for every integer d >= 49987. The method is described at
the top of the file. Expected standard output:

    closed forms of T_2, ..., T_6: equal to the exact moments at d = 2, ..., 26, hence for every d
    1 + T_2 + ... + T_5 > 1.00001 for every integer 10000 <= d <= 49986
    1 + T_2 + ... + T_5 + 2 T_6 < 1.00001 for every integer d >= 49987
    d = 49986: F_d - 1.00001 lies between 1.832259e-10 and 1.832263e-10
    d = 49987: F_d - 1.00001 lies between -1.677739e-11 and -1.677705e-11
    PASS   (1 + 1e-5)(d+1)(1+3/d)^(-d/2) > d_*(d) exactly for d >= 49987, among the integers d >= 10000

In the two lines with decimals the lower values are rounded down and the upper values are rounded up.

What is not checked here: the floating-point values of Remark 2, and the sketch of Remark 5 together
with the packing bounds it cites. Only the arithmetic comparison at the end of Remark 5 is checked
(a line PRINTED).
