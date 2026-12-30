#!/bin/sh
# Exercise the startup checks without a fan run.
set -eu
ulimit -c 0
ulimit -v 2097152
export TMPDIR=$PWD
d=$(mktemp -d "$PWD/start-XXXXXXXX")
trap 'rm -rf "$d"' EXIT
printf '%s\n' '#include "prices.h"' 'int main(){mix::startup();}' >"$d/start.cpp"
for name in crisp keen pace roomy slice pack; do
  g++ -O1 -std=c++20 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all -I"$name" "$d/start.cpp" -o "$d/run"
  "$d/run" <../stage2/repair/opp2.dat
  echo "$name startup passed"
done
