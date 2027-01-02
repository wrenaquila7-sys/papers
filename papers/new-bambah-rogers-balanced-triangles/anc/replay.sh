#!/usr/bin/env bash
# Runs the exact checks described in README.md. Usage: bash replay.sh [balance] [witness]
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
python3 -c 'assert __debug__
if not __debug__: raise RuntimeError("Enable Python assertions")'
if [ $# -eq 0 ]; then set -- balance witness; fi
for g in "$@"; do
  echo "Starting $g"
  case $g in
    balance)
      (cd balance
       python3 geometry.py
       python3 balance.py)
      ;;
    witness)
      (cd witness
       python3 witness.py triangles.json
       python3 second_check.py triangles.json)
      ;;
    *) echo "Unknown group $g" >&2; exit 1;;
  esac
  echo "Completed $g"
done
