#!/bin/sh
# Reproduce the paper twice in clean directories and compare the results.
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798675200 TZ=UTC FORCE_SOURCE_DATE=1 LC_ALL=C
work=$(mktemp -d "$PWD/.paper.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$work"
for d in first second; do
    mkdir "$work/$d"
    cp main.tex "$work/$d/main.tex"
    for pass in 1 2 3; do
        out="$work/$d/pass$pass.out"
        if ! (cd "$work/$d" && nice -n 10 pdflatex -no-shell-escape \
                -file-line-error -interaction=nonstopmode -halt-on-error main.tex >"$out" 2>&1)
        then
            tail -40 "$out"
            exit 1
        fi
    done
    if grep -iE 'warning|underfull|overfull|undefined' "$work/$d/pass3.out"; then
        echo "The last pass of the $d build needs attention."
        exit 1
    fi
done
cmp "$work/first/main.pdf" "$work/second/main.pdf"
cp "$work/first/main.pdf" main.pdf
grep '^Output written on main.pdf' "$work/first/pass3.out"
sha256sum main.tex main.pdf
