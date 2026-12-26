#!/bin/bash
# Run from a writable copy of this directory. Needs Python 3.10 or later with SymPy and mpmath.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
ulimit -v 6000000
nice -n 10 python3 -Bu check.py | tee check.log
