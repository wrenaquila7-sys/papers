#!/bin/sh
# Penalty control on the four-fan row [932000,936000] (N 56, H0 10) with four.cpp and the headers of stage3/shelf.
# At the true prices the run passes at the root. With 2097152 units (one, in units of 2^-21) subtracted per marked
# transition it must fail at the root with exit status 1.
# usage: sh penalty.sh WORKDIR    with WORKDIR an absolute path
set -eu
ulimit -c 0
ulimit -v 5800000
cd "$(dirname "$0")"
work=$1
g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 -DNICE -DSHIFTED=0 -DDEG=4 -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error -I../stage3/shelf four.cpp -o "$work/control"
for p in 0 2097152; do
  code=0
  "$work/control" 932000 936000 56 10 0 "$p" < ../stage2/repair/opp2.dat > "$work/control.$p.txt" 2>&1 || code=$?
  echo "adjustment=$p exit=$code"
  cat "$work/control.$p.txt"
  if [ "$p" = 0 ]; then
    [ "$code" = 0 ]
    grep -q '^PASS axis 932000 936000 ' "$work/control.$p.txt"
    [ "$(grep -c '^interval ' "$work/control.$p.txt")" = 1 ]
  else
    [ "$code" = 1 ]
    grep -q '^unresolved at root' "$work/control.$p.txt"
    grep -q '^FAIL axis 932000 936000 ' "$work/control.$p.txt"
  fi
done
echo 'OK penalty'
