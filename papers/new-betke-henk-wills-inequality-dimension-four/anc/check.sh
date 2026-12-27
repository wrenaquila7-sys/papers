#!/usr/bin/env bash
set -euo pipefail
ulimit -Sv 1572864
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1
unset PYTHONPATH PYTHONOPTIMIZE
root=$(cd -- "$(dirname -- "$0")" && pwd)
temp=$(mktemp -d "$root/replay.XXXXXXXX")
trap 'rm -rf -- "$temp"' EXIT
cd "$temp"
export TMPDIR="$temp"
python3 -B -S -c 'import sys; assert __debug__ and sys.version_info >= (3,10)'
for name in growth paired
do
    g++ -std=c++17 -O3 -Wall -Wextra "$root/$name.cpp" -o "$name"
done
./growth >growth.txt
./paired >pair.txt
for name in planes openings crosscheck multiple solo small column_checks
do
    python3 -B -S "$root/$name.py"
done
python3 -B -S "$root/verify.py" "$root/trees.gz"
echo 'All checks passed.'
