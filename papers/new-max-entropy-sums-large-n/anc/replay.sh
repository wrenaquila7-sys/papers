#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export TMPDIR="$PWD" XDG_CACHE_HOME="$PWD/.cache"
python3 -c 'import sys, mpmath
if not __debug__:
    sys.exit("Enable Python assertions to run these checks.")'
for name in check check2 check3 check4 check5 check6
do
    python3 -u "$name.py"
done
