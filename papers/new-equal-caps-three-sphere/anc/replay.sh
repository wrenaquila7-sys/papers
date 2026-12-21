#!/bin/bash
# Invoke with bash anc/replay.sh. No network or external data files.
set -eu
cd "$(dirname "$0")"
export TMPDIR=$PWD OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
ulimit -c 0
python3 -B identities.py
bash earlier.sh
python3 -u -B tables.py
bash build.sh
./cert
