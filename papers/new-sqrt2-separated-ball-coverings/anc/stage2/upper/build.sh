#!/bin/sh
set -eu
cd "$(dirname "$0")"
ulimit -c 0
ulimit -v 2097152
export TMPDIR="$PWD"
g++ -std=c++20 -Wall -Wextra -O3 -march=native -mprefer-vector-width=512 -fsanitize=undefined -fno-sanitize-recover=all check.cpp -o check
