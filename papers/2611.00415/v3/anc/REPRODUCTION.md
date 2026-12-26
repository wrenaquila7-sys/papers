# Reproduction record (version 3 of the supplement)

## The runs of record
- **What was run:** five byte copies of this supplement (the anc/ directory), each in a separate directory, on 22 December 2026, with
  single-threaded BLAS, at nice 10 and under a 3 GB address-space limit, on a shared machine. The copies were identical to this
  supplement except for this file and SHA256SUMS.txt, which record the runs.
- **Software:** Python 3.14.4, mpmath 1.3.0, numpy 2.5.2 and python-flint 0.9.0, on Linux.
- **Results:**
  - `PY=<python> bash run_all.sh.txt <OUTDIR>`: all 14 steps exited 0. compare.py: all 16 stored outputs reproduced and all 27
    statement checks passed, ALL REPRODUCED. Header lines (the first quoted with its semicolon replaced by a comma): "run_all.sh.txt
    started 2026-12-22 18:35:40 UTC, python 3.14.4 mpmath 1.3.0 numpy 2.5.2 python-flint 0.9.0" and "runs finished 2026-12-22 18:43:10 UTC".
  - `bash erratum/replay.sh.txt`: the grids of Theorem 2 with the allowance 0.73458 (501, 449 and 1 intervals) and the Arb recheck of all
    951 intervals reproduced erratum/expected/ byte for byte (the stored verification.txt is the output of the version 3
    check_runs.py), RESULT: ALL REPRODUCED.
  - `bash sieve/replay.sh.txt`: applications reproduced (identical to results/applications.txt).
  - `python3 v2/check_v2_numbers.py` (from anc/): ALL CHECKS PASSED, identical to v2/expected/check_v2_numbers.out.txt.
  - `PY=<python> bash v3/run_v3.sh.txt <OUTDIR>`: check_a.py (68 checks), check_b.py (103 checks), controls.py (11 controls, each failing
    as expected) and route2_ah.py exited 0 with outputs identical to v3/expected/, RESULT: ALL REPRODUCED.

## Elapsed time per step of run_all.sh.txt (monotonic clock, /proc/uptime)

| Step | Output (under OUTDIR) | Exit | Elapsed |
|---|---|---|---|
| 1 | author/cert_C3s_v7.out | 0 | 60.5 s |
| 2 | second/cert_C3_e1800.out | 0 | 2.9 s |
| 3 | second/cert_C3_e350.out | 0 | 3.0 s |
| 4 | second/cert_C3_e62.out | 0 | 0.9 s |
| 5 | second/cert_C4.out | 0 | 5.0 s |
| 6 | second/cert_qrhB3_K14_low.out | 0 | 7.0 s |
| 7 | second/cert_qrhB3p_K14_top.out | 0 | 3.5 s |
| 8 | third/js_cert/tp_bound.stdout | 0 | 15.9 s |
| 9 | third/t2_check/c3_grh.out | 0 | 329.4 s |
| 10 | third/t2_check/cert_grh_sieve.out | 0 | 4.6 s |
| 11 | audit/t2v6/audit_c4.out | 0 | 4.3 s |
| 12 | audit/t2v6/audit_grh9.out | 0 | 2.0 s |
| 13 | audit/t2v6/audit_v6.out | 0 | 5.8 s |
| 14 | audit/t2v6/check_float_cells.out | 0 | 5.3 s |
| | total | | about 450 s |

## Notes
- The machine was shared and loaded (load average about 14 to 17), and the five procedures ran at the same time, so the times are
  longer than in the run of record of version 1 (10 November 2026, 190.6 s in total for its 20 steps, c3_grh.py 135.2 s).
- The wall clock of the virtual machine can step, so the header timestamps can disagree with the monotonic step times by a few seconds.
- audit/t2v6/check_float_cells.py also writes numpy_convolve_source.txt, numpy's convolve source, for the record. It depends on the numpy
  version and is not compared.
- erratum/replay.sh.txt and sieve/replay.sh.txt write scratch directories inside erratum/ and sieve/, which is why they were run on
  copies.
