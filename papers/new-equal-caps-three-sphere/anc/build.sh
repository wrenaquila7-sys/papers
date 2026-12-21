#!/bin/bash
set -eu
g++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -Wall cert.cpp -o cert
