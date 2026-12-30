#!/bin/sh
# Recount the first grid of the 39 rows of ledger.txt made with search0.cpp, under both symmetry conventions.
# Output, one line per row, in the order of roots.txt: degree.a, then cells and options of the first grid as search0.cpp
# enumerates it, then cells and options after the symmetry convention of the main programs (the matched_* columns).
# usage: sh roots.sh WORKDIR    with WORKDIR an absolute path
set -eu
ulimit -c 0
ulimit -v 5800000
cd "$(dirname "$0")"
work=$1
for p in offset even shelf join half; do
  k=4
  shifted=0
  case "$p" in
    offset) shifted=1;;
    join|half) k=6;;
  esac
  g++ -std=c++20 -O3 -march=native -fno-sanitize-recover=undefined -fsanitize=signed-integer-overflow -DSHIFTED=$shifted -DDEG=$k -I"../stage3/$p" roots.cpp -o "$work/roots.$p"
  grep -v '^#' ledger.txt | awk -v p="$p" '$5 == p && $9 == "search0.cpp" {print $2, $3, $6, $7, $8}' | while read -r a b n h q; do
    "$work/roots.$p" "$a" "$b" "$n" "$h" "$q" < ../stage2/repair/opp2.dat
  done
done
