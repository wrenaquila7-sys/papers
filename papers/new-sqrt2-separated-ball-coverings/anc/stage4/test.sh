#!/bin/sh
# Unit tests of the return bounds and corner sets of one search version, with two deliberate corruptions.
# usage: sh test.sh VERSION WORKDIR    with VERSION one of four six1 six2 six3 six4 six5 six6 six7 and WORKDIR an absolute path
# Poison 0 must pass (exit 0), poison 1 overstates a necessary return (exit 4), poison 2 deletes a required half corner (exit 5).
set -eu
ulimit -c 0
ulimit -v 5800000
cd "$(dirname "$0")"
name=$1
work=$2
case "$name" in
  four) degree=4; prog=even; test=test.cpp;;
  six1) degree=6; prog=focus; test=test.cpp;;
  six2|six3|six4|six5) degree=6; prog=cheap; test=test.cpp;;
  six6|six7) degree=6; prog=cheap; test=test6.cpp;;
  *) echo "unknown version $name"; exit 2;;
esac
sha256sum "$test" "$name.cpp"
g++ -std=c++20 -O2 -march=native -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=undefined -DSHIFTED=0 -DDEG=$degree -DSOURCE="\"$name.cpp\"" -I"../stage3/$prog" "$test" -o "$work/test.$name"
for p in 0 1 2; do
  result=0
  "$work/test.$name" "$p" || result=$?
  echo "poison=$p exit=$result"
  if [ "$p" = 0 ] && [ "$result" != 0 ]; then exit 66; fi
  if [ "$p" = 1 ] && [ "$result" != 4 ]; then exit 66; fi
  if [ "$p" = 2 ] && [ "$result" != 5 ]; then exit 66; fi
done
echo "OK $name"
