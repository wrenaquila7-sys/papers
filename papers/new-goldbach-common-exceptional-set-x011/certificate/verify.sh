#!/bin/bash
# Usage from any directory: bash verify.sh [main|trial]
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-main}" in
    main) code=836 ;;
    trial) code=180 ;;
    *) echo 'Choose main or trial' >&2; exit 2 ;;
esac
ulimit -c 0
export LC_ALL=C
work=$(mktemp -d "$PWD/work.XXXXXXXX")
export TMPDIR="$work"
printf 'Work directory %s\n' "$work" >&2
for k in 2 3 4 5 6
do
    g++ -std=c++20 -O3 -pipe -I. -DCODE="$code" -DARITY="$k" \
        -fsanitize=signed-integer-overflow -fno-sanitize-recover=all \
        convex.cpp -o "$work/row$k"
done
{
    "$work/row2" "$code" 0 1 10
    "$work/row3" "$code" 0 1 15
    "$work/row4" "$code" 0 1 30
    "$work/row5" "$code" 0 1 120
    "$work/row5" "$code" 7 12 160
    "$work/row5" "$code" 8 1 400
    "$work/row6" "$code" 0 1 0
} | tee "$work/results"
python3 -B sum.py "$code" "$work/results"
rm -- "$work"/row{2,3,4,5,6} "$work/results"
rmdir "$work"
