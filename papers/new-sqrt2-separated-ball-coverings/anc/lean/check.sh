#!/usr/bin/env bash
# Local, sequential replay. The only dependency input is prebuilt oleans.
# Run it in a copy of this folder: it writes .build/ there, and .build/AXIOMS.txt is to be compared with AXIOMS.txt.
# Needs P6_PACKAGES (and optionally LEAN_BIN), see lean-local.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -v 16777216
if [ "$(ps -o ni= -p $$)" -lt 10 ]; then
  exec nice -n 10 bash ./check.sh "$@"
fi
mkdir -p .build
modules=(Base Active Vertex Split Rounding Mean Quadratic Corner Endpoints Joint Costs States Walk
         Constants Prices Fans Chart Passes Payments Patch Equality Packing Boundary Density Cover Counts)
flags=(-DwarningAsError=true -DautoImplicit=false)
bash ./lean-local --version
for unit in "${modules[@]}"; do
  echo "Checking $unit.lean"
  bash ./lean-local "${flags[@]}" -o ".build/$unit.olean" "$unit.lean"
done
bash ./lean-local "${flags[@]}" Audit.lean > .build/audit.txt || { cat .build/audit.txt; exit 1; }
python3 audit.py verify "${modules[@]}"
cp .build/audit.txt .build/AXIOMS.txt
