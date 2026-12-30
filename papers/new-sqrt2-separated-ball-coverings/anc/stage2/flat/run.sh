#!/bin/sh
set -eu
cd "$(dirname "$0")"
ulimit -c 0
ulimit -v 2097152
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 stability.py
python3 anchors.py
python3 near.py
sh build proof -fsanitize=undefined -fno-sanitize-recover=all
./proof <../../stage1/equal/safe6.dat
python3 finish.py
