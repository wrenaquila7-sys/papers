# Version 2 of the numerical supplement

Version 2 of the paper keeps every file of the version 1 supplement unchanged (README.md, REPRODUCTION.md, SHA256SUMS.txt,
run_all.sh.txt, compare.py and the directories author/, second/, third/, audit/, expected/). It adds three directories and this note.
SHA256SUMS_v2.txt gives the SHA-256 hash of the added files apart from the manifest itself. As in version 1, shell scripts carry an extra .txt extension because the
archive accepts only certain file types; run them with bash.

| Directory | What it holds | Paper |
|---|---|---|
| erratum/ | Revised copies of version 1 certificates, made by scripts from the version 1 files, and their stored outputs | proof of Theorem 1, Section 8, (I5), proof of Theorem 2 |
| sieve/ | Arb computations for Appendix C and Section 7.2, and the product hypotheses of the two external sieve applications | Lemma 28 (the shift bound), Section 7.2, (I4'), (I5) |
| v2/ | A separately written Arb check of the constants, GRH rows, Remark 29, endpoints and 951 sieve-factor comparisons listed below | Lemma 28, Appendix B, Section 7.2, Remark 29, endpoints, Theorem 2 |

(Lemma, remark and section numbers are those of the version 2 PDF: Appendix C contains Lemmas 27 and 28 and Remark 29.)

Appendix B (the coefficient in (I4')) uses the certificates of version 1 unchanged: audit/audit_js.py and third/js_cert/js_cert.py,
with their outputs in expected/audit/ and expected/third/js_cert/, rerun by run_all.sh.txt and checked by compare.py. Version 2
changes only the justification of their sieve constants (113 and 114): by Lemma 28 the inequalities hold with 27 in place of both,
and 27*eps < 113*eps at eps = 0.0005543 (v2/check_v2_numbers.py, section 2).

## erratum/

`bash erratum/replay.sh.txt` copies the version 1 directories into a fresh directory `erratum/replay-XXXXXXXX/`, builds the revised
certificates there with `src/prepare_a.py` and `src/prepare_b.py`, runs every computation single-threaded at nice 10 under a 2.7 GB
address-space limit, and ends with `src/check_runs.py`, which checks the JS record, the two S4 bounds and the B grids. Set `T2_AUDIT_PYTHON` to an interpreter
with python-flint and mpmath if `python3` is not one. A complete run takes about one minute. Every stored text file in `erratum/expected/` has an identical counterpart in the replay’s `results/`. The two preparation logs have no stored counterpart. The S4 and GRH audit JSON files are written under `work/anc/audit/t2v6/resume1/`. The B grid and audit JSON files are under `work/B_{budget,actual}/second/` and `work/B_{budget,actual}/`, respectively.

Files used by the proofs of version 2:

| Output in erratum/expected/ | Producer (in the replay directory) | Statement in the paper |
|---|---|---|
| twin.txt, js_cert_v1.txt | third/js_cert/tp_bound.py and third/js_cert/js_cert.py of version 1, rerun unchanged | inputs of the S4 copy of record: cert_S3P_K18.py reads tp_bound.out and the version 1 record js_cert.json (check_runs.py requires it to equal expected/third/js_cert/js_cert.json of version 1 byte for byte) |
| A_S4_log.txt | third/t2_check/cert_S3P_K18.py with 32.72 in place of 32.7 (prepare_a.py; certificate of record) | proof of Theorem 1: the piece (3000, e^32.72, 26.218) gives 0.4571018746... |
| A_S4_rat.txt | second/cert_S4.py with 32.72 | the same piece, rational cells: 0.4632520373... |
| A_S4_arb.txt, A_S4_arb.json | audit/t2v6/audit_s4.py with 32.72 | the same piece in Arb: < 0.4571018739 (logarithmic cells), < 0.4632520802 (rational cells) |
| B_budget_low.txt, B_budget_top.txt, B_budget_bridge.txt, B_budget/*.json | second/cert_qrhB3.py and second/cert_qrhB3p.py with the allowance 0.73458 (prepare_b.py, profile "budget") | proof of Theorem 2: the 501 and 449 intervals (the two grid files are identical to expected/second/ of version 1) and the added interval [159011874857757, 162224127810051] with (M, lambda) = (20, 1/10), relative margin 0.42791084... |
| B_budget_frozen.txt, B_budget/frozen_recheck.json | audit/t2v6/audit_v6.py with the allowance 0.73458 and the added interval | Arb recheck of all 951 intervals: least relative margins > 0.90301711 and > 0.42371750; the added interval > 0.42791084 for lambda = 1/10 and for its binary64 value |
| corollary4.txt | src/corollary4.py | (I5): the line "witness 32.72" gives case (a) 0.12445530... and case (b) 0.00031465351...; the other lines are controls |
| verification.txt | src/check_runs.py | checks the JS record, S4 bounds and B grids |

Other outputs of the replay are not used by the proofs of version 2. Their stored copies are omitted from this deposit. `bash erratum/replay.sh.txt` regenerates each of them byte for byte with the script it names for that output:
the text files and cn_upper.json in `results/`, GRH_arb.json as `work/anc/audit/t2v6/resume1/audit_grh9.json`, and the B_actual
JSON files in `work/B_actual/second/` and `work/B_actual/`. They are:
- middle_*.txt and GRH_grid.txt, GRH_arb.txt, GRH_arb.json: reruns of version 1 certificates whose lemmas did not change.
- dimension.txt (src/dimension.py): the product bound of the sieve hypothesis for g(p) = 1/(p-1) on the primes p >= 13. Its first line
  rechecks the bound used from Johnston's Proposition A.5 on 694 <= z <= 50000 (supremum below 1.0047647); its last line gives 1.0016664
  for z >= 50000 using Johnston's (A.2), (A.3), (A.10) and (A.15).
- cn_upper.txt, cn_upper.json, constants_verified.txt, c33_lower.txt (src/check_cn.py, src/sieve_constants.py, src/c33_lower.py):
  evaluations of the recurrence in the proof of Bordignon, Johnston and Starichkova's Theorem 6, as discussed in R. Chen's note (Zenodo,
  doi:10.5281/zenodo.24323781). Version 2 does not use these constants: its sieve bound is Lemma 27, with 27 in place of both constants.
- B_actual*.txt and B_actual/*.json: the Theorem 2 grids rechecked with the smaller allowance 0.0017 * 152, which version 2 does not use.

## sieve/

`bash sieve/replay.sh.txt` reruns the two computations on copies (single thread, nice 10, 2.7 GB) and compares each output with
`results/`. Set `PYTHON` if `python3` does not have python-flint 0.9.0.

| Script | Output | Use in the paper |
|---|---|---|
| code/applications.py | results/applications.txt | Lemma 28: c0*K*e = 9.8137... and (K*c0/3)e^(5K-2) = 25.8611... for K = 75/74, both below 27. The products 27*eps against the allowances (0.0005543, 0.00477 and 1.452e-7 are used). Section 7.2: the line "Johnston 4.18" is the first row of the table (alpha = 0.274; "coefficient with 27" 5.1197...), the line "v2 I8" is the second row (7.6375...). The line "v2 I7" (alpha = 0.273) and the last line are not used. |
| code/outer.py | results/outer.txt | the product hypotheses of the external applications, recomputed: for (I4') eps <= 0.000482326 < 0.0005543 at u >= 400, z >= 10^12; for (I5) eps <= 1.44028e-7 < 1.452e-7 at u > 10^9, log z > 4000 |
| code/environment.py | results/environment.txt | the software environment of the stored run |

`code/run-copy.sh.txt` is the launcher; in this copy the interpreter is taken from `PYTHON` (default `python3`).

## v2/

`python3 v2/check_v2_numbers.py` (python-flint 0.9.0) prints every check and ends with "ALL CHECKS PASSED"; the stored output is
`v2/expected/check_v2_numbers.out.txt`. It is written separately from the scripts above and checks:
1. the two constants of Lemma 28;
2. 27*eps against each allowance kept in the paper (113*eps in Appendix B, Delta = 0.73458 in Section 6.3, 132.6*eps in (I5));
3. both rows of the table in Section 7.2, with s, z >= 694, H >= 25, the level condition, V_* and the positivity of the brace, and
   7.637 U_low N/L^2 > 1 at L = 200;
4. Remark 29: the stored interval containing log N = 642 log 2 has (M, lambda) = (48, 0.1); the term 239 > 103 > 29 > 23 > 19 > 17 of
   T_6(D_s, z) passes the tests at positions 2 and 4 and fails at 6; u = Y^(1/3) = 16.5434613...; (75/74) log 19 / log u < 1.0636
   (both for lambda = 0.1 in binary64 and for 1/10 exactly);
5. e^32.7 < 159011874857757 and e^32.72 < 162224127810051;
6. on all 951 intervals of Theorem 2, f(s_1/(1 + eps_J)) > f(s_1) - Delta e^(2 - s_1) with eps_J = 0.00477 and Delta = 0.73458 (least
   difference 0.0985...), reading the version 1 grid files from expected/second/.

## Uniformity of the (I5) witness

Write $L=\log N$, $L_0=e^{32.72}$, $T_0=L_0/8$, $w=L-5\log L$ and
$v(T)=T-15\log T$. Bound the coefficients for $L\ge L_0$ and apply
the arithmetic inequalities for $N>\exp L_0$, so $N>X_3^8$ with
$X_3=\exp T_0$. Fix $d=1.4767$. Both log scales increase. The fixed
bounds $1/57,1/51$ for the two primorial factors persist as
$w^d,v(T)^d$ increase. The level tests persist as well. For example,
the derivative of $10^{-5}L-10\log w-2.5\log L$ exceeds
$10^{-5}-22.5/L>0$. For the support test, the derivative of $w/2-10\log w-10\log L$ is greater than
$(1-5/L)/2-30/L>0$. The two other linear-minus-log level tests have slopes
$1/4-10^{-5}-20/L$ and $10^{-5}-10/L$, both positive. The test
$1-8\alpha-160\log L/L>0$ persists because $\log L/L$ decreases.
The remaining variable tests are lower bounds on increasing functions.

Put $y=\log t$ and $a=1-d/2$. At a local base $t$, the two
values for $t(1-\beta)$ used in the majorants are

$$E_S=100e^{ay}/(d^2y^2),\qquad E_P=e^y/(40.904y).$$

Their derivatives in $y$ are $E_S(a-2/y)$ and $E_P(1-1/y)$.
At $t=v(T_0)$ these exceed 29 and $10^{10}$, respectively, and both
increase thereafter since each displayed factor is positive and increasing.
Each $E/t$ decreases, so $1/(1-E/t)$ decreases. Thus
$t^j(\log t)^b e^{-E}/(1-E/t)$ decreases for $0\le j\le4$ and $b=0,1$.
Taking the larger of the two exceptional terms preserves the bound,
since $e^{-E}/(1-E/t)$ decreases in $E$ here. For an inner supremum
at a fixed base $t_0$, first keep $\nu=E(t_0)/t_0$ fixed.
At $t\ge t_0$ the logarithmic derivative $j+b/\log t-\nu t$ is negative.
One can then move the base using the preceding derivative bounds.
Apply this first at $\log x_1(N)$ for each $N$.

For a bilinear slice with ends $Z,Y$, BJS has $Z\le Y\le(1+\varepsilon_0)Z$.
Thus $Z>x_2(Y)=Y/\log^{15}Y$. Use the character bound for the modulus
at the scale $Y$ on the whole interval. Put $T=\log Y$, $v=v(T)$ and
let $v'_Y$ be the bound called vp in the function bilinear. For the sum
over the characters, the two endpoint terms and the partial-summation
integral for the prime interval together cost at most

$$\frac{v'_Y Y}{T^5}\left(2+\frac{1}{(1-6/v)T}\right)
 \le \frac{2v_0(Y)Y}{T^5}.$$

Indeed, $x/\log^5x$ increases and
$(x/\log^6x)'=(1-6/\log x)/\log^6x$. Left limits give the same bound
at the half-open endpoints. This uses the local modulus scale before
replacing $v(T)$ by $v(T_0)$.

The remaining terms of the character majorants and of $m$ decrease.
In particular, $t^{6.5}/(t-5\log t)^{10}=t^{-3.5}(1-5\log t/t)^{-10}$
and $T^5/v^{10}=T^{-5}(1-15\log T/T)^{-10}$.
For $t^j e^{-ct}$ and $t^j e^{-c\sqrt t}$ the derivatives of the
logarithms with respect to $\log t$ are $j-ct$ and $j-c\sqrt t/2$.
All such factors in these expressions decrease already at
$v(T_0)>2\cdot10^{13}$. Their partial-summation multipliers decrease
as the denominators increase.

For the suprema entering $a(X_2)$, put $u=\log L$, $r=\log u$ and
$q=\log(10\log w)$. The factors in cm decrease since $u/L$ decreases,
$L/w=(1-5u/L)^{-1}$, and $r,\log(d\log w)$ increase. The numerator
uses $\log(d\log w)\le\log d+r$. In a1 the factor $u/(L^{2-d}rq)$
decreases because $1/u<2-d$. In aval use $q\le\log10+r$ in the
numerator. The logarithmic derivative
$d\log(r(\log10+r))/d\log L=(1/r+1/(\log10+r))/u$ is less than $d$.
Hence both $r(\log10+r)/L^d$ and $r/(L^d q)$ decrease.
The exponential deletion terms decrease by the same derivative tests.
This bounds each nested supremum by its majorant at the left endpoint.

In SB the sieve argument $4-8\alpha-160u/L$ increases to $4-8\alpha$.
Thus $f$ increases and $1-f,F-1,h$ decrease. All products subtracted
from the positive brace decrease. The multiplier of ps+dt is bounded
using $u/L$ decreasing and $q$ increasing. In SA the positive factor
$1-32.02/L^2$ increases. In sumq, mainB, remB and rest the nonconstant
positive factors decrease, including $(1-e^{-L/8})^{-1}$ and $L^5e^{-L/8}$.
For BJS (169), dividing the remainder bound by $U_N N/L^2$ contributes
lv times invU. For the intervals of BJS (180) there are at most $1+j_0$,
where $j_0=5L/(24\log(1+\varepsilon_0))$. The witness therefore
multiplies the summed remainder by $1+1/j_0$, also decreasing.
The odd-primorial estimate in Appendix B with $t=10\log w$ covers the
number of exceptional-divisor remainders in BJS (146). These comparisons
apply in each exceptional-modulus case. Finally $L^2(e^{-L}+e^{-L/2})$
decreases and is below $0.0002/\mathrm{invU}$ at $L_0$, paying for the
unit and the prime squares.

## Software

The stored outputs of version 2 were produced with Python 3.14.4, python-flint 0.9.0, mpmath 1.3.0 and NumPy 2.5.2, single-threaded.
