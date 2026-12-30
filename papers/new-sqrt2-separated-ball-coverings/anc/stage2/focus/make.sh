#!/bin/sh
set -eu
g++ -std=c++20 -Wall -Wextra -O3 -march=native -mprefer-vector-width=512 -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error "$@" cert.cpp -o run
