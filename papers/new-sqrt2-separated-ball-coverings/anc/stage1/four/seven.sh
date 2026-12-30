#!/bin/sh
set -eu
cd "$(dirname "$0")"
g++ -std=c++20 -O3 -Wall -Wextra -ftrapv -DCHECK_SEVEN body.cpp -o seven
./seven
