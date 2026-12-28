#!/bin/bash
# Run from this directory. The tests need only Python's standard library (Python 3.10 or later)
# and the POSIX program date, which stamps each line of output.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
ulimit -v 6000000
for suite in check boundary_check finite_check rank_one_check; do
  nice -n 10 python3 -IBu "$suite.py" | tee "$suite.log"
done
