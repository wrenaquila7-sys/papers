#!/bin/bash
# Start this script under nice -n 10. Single-threaded jobs, one at a time.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -v 3000000
export TMPDIR=$PWD PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
out=$(mktemp -d run.XXXXXX)
echo "Run directory $out"
(cd ../frozen && sha256sum -c ../FROZEN.sha256) > "$out/inputs.log"
cat "$out/inputs.log"
g++ --version > "$out/tools.log"
python3 --version >> "$out/tools.log"
make -B -j1 checker padded tests
cp prepare.log "$out/"
sha256sum Makefile run.sh launch.py prepare.py tests.py *.hpp *.cpp checker padded tests > "$out/files.sha256"
for exe in checker padded; do
    python3 -B launch.py "$out/$exe" "$exe"
    python3 -B launch.py "$out/$exe-margin" "$exe" --margin
    grep -E 'TOTAL|PASS' "$out/$exe.log" "$out/$exe-margin.log"
done
python3 -B tests.py > "$out/tests.log" 2>&1
cat "$out/tests.log"
echo "All checks passed in $out"
