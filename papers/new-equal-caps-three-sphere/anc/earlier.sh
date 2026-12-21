#!/bin/bash
set -eu
cd "$(dirname "$0")"
d=frozen
python3 -B -c 'import sys
if not __debug__: sys.exit("Python assertions required")'
python3 -B "$d/exact600.py"
for n in 8 120; do
 g++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off -frounding-math -UNDEBUG "$d/triples$n.cpp" -o "old$n"
 ./old$n
done
