#!/bin/sh
set -eu
cd "$(dirname "$0")"
ulimit -c 0
ulimit -v 2097152
export TMPDIR="$PWD"
sh build.sh
check_axis(){
    ./check "$@" < ../../stage1/equal/safe6.dat
}
check_axis 4 950000 -32 1 0
check_axis 4 950000  14 3 142000 45000
check_axis 4 950000  22 4 113000 51000
check_axis 6 897000 189
