#!/bin/bash
# Run from this directory. The programs need only Python's standard library (Python 3.9 or later).
set -euo pipefail
ulimit -v 6000000
for prog in check_examples check_algebra pentagon; do
  nice -n 10 python3 -IBu "$prog.py" | tee "$prog.log"
done
