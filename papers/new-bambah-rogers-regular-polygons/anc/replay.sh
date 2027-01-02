#!/usr/bin/env bash
if [ -z "${BASH_VERSION:-}" ]; then echo "Run this script with bash" >&2; exit 2; fi
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD"
ulimit -c 0
python3 -c 'assert __debug__
if not __debug__: raise RuntimeError("Enable Python assertions")'
group=$(printf '%s' "$*")
if [[ -z "$group" ]]; then group="odd3 oddother pentagon family polygons extra meshes";fi
for g in $group; do
echo "Starting $g"
case $g in
odd3)
 (cd odd3
 g++ -O3 -std=c++20 -ffp-contract=off -fno-fast-math -DINTEGER certify.cpp -o dyadic
 ./dyadic 9
 ./dyadic -15)
 ;;
oddother)
 (cd oddother
 for j in cartesian continuum caps;do
   g++ -O3 -std=c++20 -ffp-contract=off -fno-fast-math -march=native "$j.cpp" -o "$j"
 done
 ./cartesian 5 data/pentagon.coef
 ./cartesian 7 data/heptagon.coef
 ./cartesian 11 data/family.coef
 ./cartesian 13 data/family.coef
 ./caps
 ./continuum contact
 ./continuum local
 for j in {0..26};do ./continuum search "$j" 27;done)
 ;;
pentagon)
 (cd pentagon
 python3 pent4b.py 43/100 1)
 ;;
meshes)
 (cd polygons
 python3 shape_verify.py)
 ;;
polygons|family|extra)
 (cd polygons
 python3 - <<'PY'
import json
from pathlib import Path
data=json.loads(Path('prices.json').read_text())
assert len(data)==46
for f in ['poly3','hard3','poly4']:
    Path(f).mkdir(exist_ok=True)
for k,v in data.items():
    path=Path(k)
    assert path.parent.name in ['poly3','hard3','poly4'] and len(path.parts)==2 and path.suffix=='.json'
    path.write_text(json.dumps(v))
PY
 if [[ "$g" == "polygons" ]]; then
   python3 r3verify.py --jets poly3/*.json hard3/*.json
 elif [[ "$g" == "extra" ]]; then
   for f in kite3 trans3 retained3 quarter flatbase3 trapcheck words6 sqcheck sqinterpolate cycles4; do python3 "$f.py";done
   python3 grid4.py 2 0 0
   python3 grid4.py 3 0 0
   python3 grid4.py 3 2 0
 else
   args=".465 .47 .5 .6 .7 .75 .8 .85 .9 .98 1"
   python3 jets4.py $args
   python3 walljets4.py
   python3 interval4.py $args | tee verified-intervals.txt
   python3 wall4.py | tee verified-wall.txt
   python3 audit4.py
 fi)
 ;;
*) echo "Unknown group $g" >&2;exit 1;;
esac
echo "Completed $g"
done
