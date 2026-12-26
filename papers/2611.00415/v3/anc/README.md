# Numerical supplement to "Every even integer greater than 2 is a prime plus a product of at most 18 primes" (version 3)

This supplement, the anc/ directory of the record, holds every program and output behind the numerical statements of version 3 of the
paper (built from the TeX source in the parent directory). The paper proves three results:
- Theorem 1: at most 18 prime factors,
- Theorem 2: at most 14, assuming that no Dirichlet L-function vanishes in Re s > 7/8,
- Theorem 3: at most 9, under the generalised Riemann hypothesis.

Lemma, proposition, remark and equation numbers below are those of the version 3 PDF unless stated otherwise. Shell scripts carry an
extra .txt extension, and stored text outputs in expected/ directories carry an extra .txt as well (expected/second/cert_C4.out.txt is
the stored second/cert_C4.out), because the archive accepts only certain file types. SHA256SUMS.txt gives the SHA-256 hash of every
other file of the supplement.

## What changed in version 3

Version 2 proved Theorem 1 for exp(2736.86) <= N <= exp(e^32.72) from the input (I4'), and took log N > e^32.72 of Theorems 1 and 2
from the input (I5). Version 3 proves log N >= 2736.86 by the new Section 5 and uses neither input (see "Changes in version 3" at the
end of Section 1 of the paper). Accordingly:
- **Added:** v3/, the numerical checks of Section 5 in two separately written implementations, positive controls and the bound of
  Remark 16 (described below).
- **Removed** (they remain in the record of version 2, hexagon:2611.00415v2):
  - the certificate of (I4') and its audit: third/js_cert/js_cert.py, audit/audit_js.py, audit/independent_check.py, audit/js_uniform.py,
    author/fF_enclose.py (the f and F values of the former Appendix B), and their outputs,
  - the certificates of the former Lemma 16, the numerical condition of the former Lemma 15 (counting inside the sieve of Johnston and
    Starichkova): second/cert_S4.py,
    third/t2_check/cert_S3P_K18.py, audit/t2v6/audit_s4.py, erratum/src/prepare_a.py and their outputs (erratum/expected/A_S4_*),
  - the evaluation behind (I5): erratum/src/corollary4.py and erratum/expected/corollary4.txt, and the reruns erratum/expected/twin.txt
    and js_cert_v1.txt that fed the former Lemma 16,
  - scripts that version 2 shipped but did not use: erratum/src/check_cn.py, sieve_constants.py, c33_lower.py (evaluations of the
    recurrence behind the constants of Bordignon, Johnston and Starichkova's Theorem 6), and sieve/code/outer.py with its output (the
    product hypotheses of the external applications behind (I4') and (I5)),
  - the manifests of version 2 (SHA256SUMS_v2.txt, erratum/SHA256SUMS.txt) and REPRODUCTION_v2.md, whose content that still applies is
    in this file.
- **Edited:** run_all.sh.txt and compare.py (the steps and checks of the removed certificates are deleted, and the statement labels
  follow version 3), erratum/replay.sh.txt and erratum/src/check_runs.py (only the certificate of Theorem 2 is regenerated, and the
  result is compared with erratum/expected/, whose verification.txt is the new output of check_runs.py), sieve/replay.sh.txt (outer.py
  removed), REPRODUCTION.md (a run of version 3), SHA256SUMS.txt (all files) and this file. Every other kept file is byte for byte the
  file of version 2.

## Contents

| Directory | Contents | Arithmetic |
|---|---|---|
| author/ | cert_C3s.py (Lemma 6), with its helpers cert_C2.py and cert_C3.py (the coefficients of Lemma 4), cert_C3s_v7.py, the driver that prints the rows of Lemma 7 and values used in Remarks 23 and 32, cert_qrh_range.py (the margin of Lemma 26, imported by second/) | mpmath iv, outward-rounded |
| second/ | cert_C3.py (Lemma 7), cert_C4.py (Lemma 10), cert_qrhB3.py and cert_qrhB3p.py (the grids of Theorem 2) | Arb via python-flint, direct float convolutions with relative-error inflation |
| third/js_cert/ | tp_bound.py (the twin-prime constant, read by cert_grh_sieve.py) | mpmath iv |
| third/t2_check/ | c3_grh.py (Lemmas 7 and 29), cert_grh_sieve.py (Lemma 31) | mpmath iv, direct float convolutions with inflation |
| audit/t2v6/ | audit_c4.py, audit_grh9.py, audit_v6.py, check_float_cells.py: independent audits of Lemmas 7, 10, 29 and 31, of the 950 grid rows of Theorem 2 and of every float cell weight, and frozen/second/: the two grid parameter files, as copied for the audit | Arb (256-bit) |
| expected/ | the stored outputs of the steps of run_all.sh.txt | |
| erratum/ | src/prepare_b.py, which makes the copies of the version 1 grid certificates with the allowance 0.73458 and the added interval of Theorem 2, src/check_runs.py, src/dimension.py, replay.sh.txt and the stored outputs expected/ | Arb, mpmath iv |
| sieve/ | code/applications.py (Lemma 34 and the table in Section 7.2), code/environment.py, the launcher code/run-copy.sh.txt, replay.sh.txt and results/ | Arb |
| v2/ | check_v2_numbers.py, a separately written Arb check of Lemma 34, the table in Section 7.2, Remark 35, endpoints and the 951 sieve-factor comparisons of Theorem 2, with its stored output | Arb |
| v3/ | check_a.py and check_b.py (Section 5, two implementations), controls.py, route2_ah.py, run_v3.sh.txt and the stored outputs expected/ | Arb (256-bit, 1024-bit for the zeta values in check_b.py), exact rationals |

The scripts under audit/ were written separately from the certificates and recompute the same quantities by other methods. The paper's
computations section (Section 8) says which implementation certifies each step.

**Code.** The code of every script kept from version 1 is the code that produced the stored outputs, with these exceptions: the file paths
follow this layout (the grid scripts import ../author/cert_qrh_range.py, and audit/t2v6/audit_v6.py reads frozen/second/), and one
descriptive string in a function that the supplement does not run has been reworded. Docstrings and comments describe what each script
certifies, in the lemma numbering of version 1 or 2 where they were written then (see the table of numbers at the end).

**The grid parameter files.** audit/t2v6/frozen/second/*.json are second/'s grid files, as copied for the audit before a display change.
They agree with expected/second/*.json in every endpoint and every parameter (M, lambda). They differ only in the last digits of the
displayed float margins (relative difference at most 3.4e-16). audit_v6.py uses those floats only to choose which rows its report
samples, and it recomputes every margin in Arb.

**Where the hypotheses of Lemma 26 are checked (Theorem 2's grids).**
- author/cert_qrh_range.py's `margin_iv` checks the conditions on M, L1, lambda, H, s1, s2, F(s1) and the V factors. Of the conditions on
  z1 it checks only z1 >= 694 and z1^(M-1) = N/z >= 10372.
- The condition z1 >= 10372 is applied by second/cert_qrhB3.py and second/cert_qrhB3p.py themselves. Their search stops below
  log 10372 + 0.01, and an Arb assertion z1 > 10372 holds on every interval.
- The condition z1 >= 8e9 is asserted in Arb by second/cert_qrhB3p.py, inside `bad_up`, on every interval of the top grid.

## Section 5 (v3/)

- **check_a.py** and **check_b.py** check every numerical inequality of Section 5 in ball arithmetic at 256 bits (1024 bits for the zeta
  values in check_b.py), with each decimal input enclosed in a ball that contains its exact value, and the recurrence of Lemma 19 in exact rationals. Inequalities between a constant
  and a quantity that decreases in L are checked at the left end of the range where they are used (L0 = 2736.86 for Lemmas 15-19 and
  Proposition 20, L = 10^14 < e^32.72 for Lemma 21 and Proposition 22, and check_b.py also at L = e^32.72). check_b.py also evaluates
  the inequalities of Lemma 15 and the bound of Remark 16 on a grid of 102 points from L0 to e^32.72. The cores of the two programs were
  written separately. The blocks marked ADDED in both were appended when the paper was assembled, to cover the remaining statements of
  Section 5 as printed. Both recompute the values that Remark 23 quotes for the conditions of Lemmas 6 and 8 (Section 3) as
  enclosures, by different methods: check_a.py from prime sums up to 10^6 (Mertens' constant and the sums of order at most 4),
  10^4 (orders 5 to 30) and 1000 (higher orders), with tails bounded through theta(t) < c_theta t, and the recurrence of Remark 5,
  check_b.py from the zeta function (Mertens' constant and the prime sums of low order) and power series.
- **controls.py**: positive controls. Each recomputes one inequality with one parameter or constant pushed past what the proof
  can afford (13 small prime factors, the left end L = 2600, k < W^15, T0 = L^100, Delta = 1/(800 log L), u = 500 in Lemma 18,
  log L = 34 in Lemma 19, 1.9 in place of e in Lemma 17, 8 in place of 9 in Remark 16, 0.3 in place of 2 in the zero counts of
  Lemma 21, and 0.62825 in place of 0.628287 in Remark 23) and asserts that the inequality then fails.
- **route2_ah.py**: the bound of Remark 16 (Akbary and Hambrook, Theorem 1.2, on the same dyadic blocks: below 9 N/L^3, decreasing
  in L), at four values of L. check_a.py and check_b.py evaluate the same bound in their own code (check_b.py summed exactly over the
  blocks, with c0 computed from the formula of Akbary and Hambrook).
- **run_v3.sh.txt** runs the four programs and compares their outputs with v3/expected/.

| Statement in Section 5 | check_a.py | check_b.py |
|---|---|---|
| Lemma 15 (mean value bound): T to psi, type I, bilinear constants, blocks, 2.01/W, 42.2 < 43 | yes | yes (and on a grid) |
| Remark 16 (9 in place of 43) | yes (and route2_ah.py) | yes (block by block, and on a grid) |
| Lemma 17: e(1 + 0.46L) < 1.3L, prod_p (1 + 1/(p(p-1))) < e, 1.3 * 43 < 60 | yes | yes |
| (6): f(2.70/1.01) > 0.68, F(2.70/1.01) < 1.34, F(1.02/1.01) < 3.6 | yes | yes |
| Lemma 18 at u = 20000 | yes | yes |
| Lemma 19: b_1 < 4.52, 0.025736 < c14 < 0.025737 | yes | yes |
| Proposition 20: mass, V > 320/L, W < z, levels, 0.2861, Brun-Titchmarsh factor, final margin, eta >= 13 | yes | yes |
| Lemma 21: McCurley box, hypotheses of Appendix A, trivial zeros, the two zero counts from (I12), low and high zeros, |T(chi)| < N/L^20 | yes | yes |
| Proposition 22: 20001 + 42 log L < 0.01L, theta(20000) < 20001, remainders < 61N/L^2, mass X > 0.99N, V_* > 1/(4 log z), Brun-Titchmarsh factor for v^6 (2L/(L - 42 log L) < 3, phi(v^6) >= 486), V' <= 2V_*, final margin | yes | yes |
| Remark 23: c13 > 0.075, the count with 13 small factors fails | yes | yes (and controls.py) |
| Remark 23: (eq:C3) at (e^1800, 17) > 0.5646 and at (exp(2736.86), 18) > 0.628287, the k-sum > 0.4961 > G_0, (eq:C4) at K = 17 about 1.07 | yes | yes |

## How to run

    PY=/path/to/python bash run_all.sh.txt [OUTDIR]          # certificates kept from version 1, then compare.py
    T2_AUDIT_PYTHON=/path/to/python bash erratum/replay.sh.txt # Theorem 2 with the allowance 0.73458 and the added interval
    PYTHON=/path/to/python bash sieve/replay.sh.txt           # Lemma 34 and the table of Section 7.2
    python3 v2/check_v2_numbers.py                            # the separately written check of version 2 (run from anc/)
    PY=/path/to/python bash v3/run_v3.sh.txt [OUTDIR]         # Section 5

The interpreters must have mpmath, numpy and python-flint (`pip install mpmath numpy python-flint`). REPRODUCTION.md records a complete
run of all five. erratum/replay.sh.txt and sieve/replay.sh.txt write scratch directories inside erratum/ and sieve/, so run them on a
copy of the supplement.

**run_all.sh.txt** copies the code tree into OUTDIR (default ./out), because some scripts read and write files next to themselves, and runs
the 14 steps below single-threaded, at nice 10 where available. compare.py then (1) compares every output with expected/ (text line by
line, ignoring blank lines and `#` header lines, JSON value by value) and (2) checks each numerical statement of the paper in the fresh
outputs, by parsing the printed enclosures and comparing them with the paper's displayed bounds as exact decimals. It prints
`ALL REPRODUCED` and exits 0 only if everything passes.

| Step | Command (in OUTDIR/...) | Writes |
|---|---|---|
| 1 | author/cert_C3s_v7.py | cert_C3s_v7.out |
| 2 | second/cert_C3.py 1800 4e18 0.2 18 | cert_C3_e1800.out |
| 3 | second/cert_C3.py 350 4e18 0.2 13 14 16 | cert_C3_e350.out |
| 4 | second/cert_C3.py 62 4e18 0.2 9 | cert_C3_e62.out |
| 5 | second/cert_C4.py 2736.86 1800 0.02 0.02 17 18 | cert_C4.out |
| 6 | second/cert_qrhB3.py 14 350 51046 1.01 0.05 200 | cert_qrhB3_K14_low.out, cert_qrhB3_K14_350_51046.json |
| 7 | second/cert_qrhB3p.py 14 51046 159011874857757 1.05 0.05 200 | cert_qrhB3p_K14_top.out, cert_qrhB3p_K14_51046_159011874857757.json |
| 8 | third/js_cert/tp_bound.py | tp_bound.out |
| 9 | third/t2_check/c3_grh.py | c3_grh.out |
| 10 | third/t2_check/cert_grh_sieve.py | cert_grh_sieve.out |
| 11 | audit/t2v6/audit_c4.py | resume1/audit_c4.json |
| 12 | audit/t2v6/audit_grh9.py | resume1/audit_grh9.json |
| 13 | audit/t2v6/audit_v6.py | audit_v6.json (with an elapsed_seconds field that compare.py ignores) |
| 14 | audit/t2v6/check_float_cells.py | check_float_cells.out, numpy_convolve_source.txt (numpy's source, for the record, not compared) |

**erratum/replay.sh.txt** copies the version 1 directories into a fresh directory erratum/replay-XXXXXXXX/, builds the copies of the grid
certificates with the allowance 0.73458 (src/prepare_b.py, profile "budget"), runs the three grids and the Arb recheck of all 951
intervals single-threaded at nice 10 under a 2.7 GB address-space limit, runs src/check_runs.py, and compares the outputs with
erratum/expected/. It also runs src/dimension.py, a recheck of the product bound used from Johnston's Proposition A.5 on
694 <= z <= 50000 (supremum below 1.0047647) and of the bound 1.0016664 for z >= 50000, whose output is not stored.

| Output in erratum/expected/ | Producer | Statement in the paper |
|---|---|---|
| B_budget_low.txt, B_budget_top.txt, B_budget_bridge.txt, B_budget/*.json | second/cert_qrhB3.py and second/cert_qrhB3p.py with the allowance 0.73458 | proof of Theorem 2: the 501 and 449 intervals (the two grid files are identical to expected/second/) and the added interval [159011874857757, 162224127810051] with (M, lambda) = (20, 1/10), relative margin 0.42791084... |
| B_budget_frozen.txt, B_budget/frozen_recheck.json | audit/t2v6/audit_v6.py with the allowance 0.73458 and the added interval | Arb recheck of all 951 intervals: least relative margins > 0.90301711 and > 0.42371750, the added interval > 0.42791084 for lambda = 1/10 and for its binary64 value |
| verification.txt | src/check_runs.py | the checks above |

**sieve/replay.sh.txt** reruns code/applications.py on a copy (single thread, nice 10, 2.7 GB) and compares the output with
results/applications.txt. Its lines used by the paper: c0*K*e = 9.8137... and (K*c0/3)e^(5K-2) = 25.8611... for K = 75/74, both
below 27 (Lemma 34), the product 27*eps against the allowance of Theorem 2 (0.00477), and the lines "Johnston 4.18" (first row of the
table in Section 7.2, coefficient 5.1197...) and "v2 I8" (second row, 7.6375...). Its lines for 0.0005543 and 1.452e-7 (the former
(I4') and (I5)), "v2 I7" and the last line are not used.

**v2/check_v2_numbers.py** prints every check and ends with "ALL CHECKS PASSED". It checks the two constants of Lemma 34, 27*eps against
the allowance Delta = 0.73458 of Section 6.3 (its comparisons with 113*eps and 132.6*eps concern the former (I4') and (I5) and are not
used), both rows of the table in Section 7.2, Remark 35, the endpoints e^32.7 < 159011874857757 and e^32.72 < 162224127810051, and
on all 951 intervals of Theorem 2 that f(s_1/(1 + eps_J)) > f(s_1) - Delta e^(2 - s_1).

## Statement -> script -> output (sections other than 5)

**UB** means an upper bound at fixed admissible parameters, which proves the condition. **LB** means a lower bound for the left side,
which disproves it at the stated parameters only.

| Paper statement | Kind | Script(s) | Output line |
|---|---|---|---|
| Lemma 7: (e^1800, 18) < 0.209801 | UB | author/cert_C3s_v7.py, second/cert_C3.py | cert_C3s_v7.out row 1, cert_C3_e1800.out |
| Lemma 7: (e^1800, 17) > 0.5646 | LB | author/cert_C3s_v7.py (also v3/check_a.py and v3/check_b.py) | cert_C3s_v7.out row 2 |
| Lemma 7: (e^350, 14) < 0.149761 | UB | author/cert_C3s_v7.py, second/cert_C3.py | cert_C3s_v7.out row 3, cert_C3_e350.out, K = 14 |
| Lemma 7: (e^62, 9) < 0.241386 | UB | third/t2_check/c3_grh.py (row w = 11), also author/ and second/ | c3_grh.out, cert_C3s_v7.out row 4, cert_C3_e62.out |
| Lemma 10: < 0.406804 against > 0.986659 | UB | second/cert_C4.py | cert_C4.out, K = 18 |
| Remark 23: Lemma 8 about 1.07 at K = 17 | UB, not established | second/cert_C4.py (also v3/check_a.py and v3/check_b.py) | K = 17 row |
| Remark 23: (exp(2736.86), 18) at delta = 1/5 > 0.628287, so the k-sum exceeds 0.4961 | LB | author/cert_C3s_v7.py (also v3/check_a.py and v3/check_b.py) | cert_C3s_v7.out row 5 |
| Theorem 2: 501 and 449 intervals, margins 0.9030..., 0.4237..., z1 > 10493 (M <= 48) and log z1 >= 1595.1875 (M <= 32) | UB per interval | second/cert_qrhB3.py, cert_qrhB3p.py (with author/cert_qrh_range.py) | the two .out files and JSONs |
| Theorem 2: the added interval, margin > 0.42791084 | UB | erratum/ (copies made by src/prepare_b.py) | erratum/expected/B_budget_bridge.txt, B_budget_frozen.txt |
| Lemma 29: < 0.147535 and < 0.139061 | UB | third/t2_check/c3_grh.py | rows w = 19, w = 23 |
| Lemma 31: 238 intervals, max < 0.000265 | UB per interval | third/t2_check/cert_grh_sieve.py | K = 9, presieve = False |
| Remark 32: K = 8 at e^73 (w = 29) > 0.363, Lemma 6's left side at (e^73, 8) about 1.004, the sieve range with Lemma 13 passes K = 8 | LB, LB, UB | c3_grh.py, author/cert_C3s_v7.py, cert_grh_sieve.py | rows w = 29, K = 8, cert_C3s_v7.out row 6, K = 8, presieve = True |
| Section 8, the independent audit's bounds: < 0.2097564 (Lemma 7), < 0.4067970 (Lemma 10), < 0.2413750, < 0.1475264, < 0.1390529 (Lemmas 7, 29), every row < 0.000265 (Lemma 31), > 0.42371750647 (Theorem 2) | UB / LB of margins | audit/t2v6/*.py | resume1/audit_*.json, audit_v6.json |
| Section 8: the float cell weights and J values checked in Arb | check | audit/t2v6/check_float_cells.py | check_float_cells.out |

## Numbers of version 1 and 2 used in the comments of kept scripts

| Version 2 | Version 3 |
|---|---|
| Lemmas 4, 6, 7, 8, 10, 11, 12, 13 and Remarks 5, 9, 14 | the same numbers |
| Lemmas 15 and 16 and Remark 17 (the Johnston-Starichkova range) | removed (Remark 17 is now Remark 23, about Lemmas 7 and 8 and Proposition 20) |
| Proposition 18, Lemmas 19 and 20, Remark 21 (the 7/8 hypothesis) | Proposition 24, Lemmas 25 and 26, Remark 27 |
| Lemmas 22-25 and Remark 26 (GRH) | Lemmas 28-31 and Remark 32 |
| Lemmas 27, 28 and Remark 29 (Appendix C) | Lemmas 33, 34 and Remark 35 (Appendix B) |
| Appendix B (the coefficient in (I4')) | removed |

## Software

The stored outputs of version 1 and 2 were produced with Python 3.14.4, python-flint 0.9.0, mpmath 1.3.0 and NumPy 2.5.2,
single-threaded. The outputs in v3/expected/ and the new erratum/expected/verification.txt were produced with the same versions.
