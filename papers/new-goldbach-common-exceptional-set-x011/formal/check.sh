#!/bin/bash
# Run with Lean 4.36.0 in a compiled Mathlib environment.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "$PWD/build.XXXXXXXX")
export LEAN_PATH="$out:${LEAN_PATH:-}" TMPDIR="$out" LEAN_NUM_THREADS=1
lean --version
for name in WalkCore Clip CapTransfer Gate Margins
do
    lean -j1 --tstack=32768 -DmaxRecDepth=6000 -o "$out/$name.olean" "$name.lean"
done
printf 'Checked five files. Objects in %s\n' "$out"
