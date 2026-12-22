CXX = g++
CXXFLAGS = -O3 -std=c++20 -Wall -Wextra -fno-fast-math -ffp-contract=off -frounding-math
export TMPDIR := $(CURDIR)
.NOTPARALLEL:
all: checker
frozen.hpp: prepare.py ../frozen/cert32_C.json ../frozen/consts32.json
	python3 -B prepare.py > prepare.log
	cat prepare.log
checker: main.cpp interval.hpp tables.hpp shape.hpp local.hpp frozen.hpp
	$(CXX) $(CXXFLAGS) main.cpp -o $@
.DELETE_ON_ERROR:
padded: main.cpp interval.hpp tables.hpp shape.hpp local.hpp frozen.hpp
	$(CXX) $(CXXFLAGS) -DPADDED main.cpp -o $@
tests: tests.cpp interval.hpp tables.hpp shape.hpp frozen.hpp
	$(CXX) $(CXXFLAGS) tests.cpp -o $@
test: tests tests.py
	python3 -B tests.py
.PHONY: test all
