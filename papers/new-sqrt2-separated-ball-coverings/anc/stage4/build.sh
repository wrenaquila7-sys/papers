#!/bin/sh
# Build one search program of stage4 against the headers of a fan program of stage3 (or stage2/even for the band).
# usage: sh build.sh PROGRAM SOURCE OUTPUT    with OUTPUT an absolute path, for example: sh stage4/build.sh even four.cpp "$PWD/even.four"
set -eu
ulimit -c 0
ulimit -v 5800000
cd "$(dirname "$0")"
prog=$1
src=$2
out=$3
k=6
d=../stage3/$prog
opts=""
case "$prog" in
  even|offset|shelf) k=4;;
  band) k=4; d=../stage2/even;;
  join|half) ;;
  focus|hybrid|dual) opts="-DIMPROVE";;
  *) opts="-DIMPROVE -DSCREEN";;
esac
shifted=0
if [ "$prog" = offset ]; then shifted=1; fi
if [ "$src" = search0.cpp ]; then
  # the flags of the recorded search0 runs
  g++ -std=c++20 -O3 -march=native -DNICE -DDEG=$k -DSHIFTED=$shifted -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error -I"$d" search0.cpp -o "$out"
else
  g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 -DNICE -DSHIFTED=$shifted -DDEG=$k -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error -I"$d" "$src" -o "$out" $opts
fi
