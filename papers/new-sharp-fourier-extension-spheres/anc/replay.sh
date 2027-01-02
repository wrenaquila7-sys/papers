#!/usr/bin/env bash
# Run from any location. Use a fresh scratch directory for the full replay.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
base="$(cd -- "$(dirname -- "$0")" && pwd)"
py="${PYTHON:-python3}"

if [[ "$#" -gt 1 || ( "$#" -eq 1 && "$1" != "--quick" ) ]]
then
    echo 'Usage: bash replay.sh [--quick]' >&2
    exit 2
fi
"$py" -c '
import flint, sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
print(sys.version, "python-flint", flint.__version__)
'
"$py" "$base/verify.py" --tiling
"$py" "$base/checkR.py"
"$py" "$base/tailcheck.py"
"$py" "$base/controls.py"

if [[ "$#" -eq 1 ]]
then
    echo 'QUICK PASS (no full regeneration)'
    exit 0
fi
scratch="$(mktemp -d "${TMPDIR:-/tmp}/sphere.XXXXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT

echo 'Regenerating low cells'
"$py" "$base/run.py" 8 39 > "$scratch/certified-low.log"
echo 'Regenerating high cells'
"$py" "$base/runhigh.py" 40 499 > "$scratch/certified-high.log"
echo 'Regenerating cells below six, d = 8 to 119'
"$py" "$base/subrun.py" 8 119 > "$scratch/q1.log"
echo 'Regenerating cells below six, d = 120 to 269'
"$py" "$base/subrun.py" 120 269 > "$scratch/q2.log"
echo 'Regenerating cells below six, d = 270 to 390'
"$py" "$base/subrun.py" 270 390 > "$scratch/q3.log"
echo 'Regenerating cells below six, d = 391 to 499'
"$py" "$base/subrun.py" 391 499 > "$scratch/q4.log"
"$py" "$base/verify.py" --logs "$scratch"
