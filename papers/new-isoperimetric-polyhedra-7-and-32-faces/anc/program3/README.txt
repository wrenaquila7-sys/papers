PROGRAM 3: an independent check of the four inequalities for thirty-two faces (Proposition "four" of the paper)

What it is
  A third program, written independently of programs 1 and 2, from the statements in the paper and the two data files in frozen/
  (cert32_C.json, the coupling tables; consts32.json, the constants). It shares no code with the other two programs.

What it checks
  The four per-triangle inequalities of the thirty-two-face certificate on the whole closed domain of circumradius R <= 45.1 degrees,
  with the knots and kappa read as exact decimals, and the zero of the k = 1 inequality only at the optimal triangle (up to congruence).
  - Arithmetic: its own binary64 interval arithmetic with directed rounding (compiled with -frounding-math -fno-fast-math
    -ffp-contract=off) and its own series bounds. A second build ("padded", -DPADDED) uses a second rounding scheme; both must agree.
  - Inputs: prepare.py translates only the frozen JSON into exact rational enclosures (Python fractions, no floating point) and writes
    the C++ header frozen.hpp. It also prints the constants and checks the tables (zero column, rowwise monotonicity).
  - Coordinates: the three contacts of a triangle on the circle of angular radius R, described by the planar chord angles a_i
    (a_i > 0, a_1 + a_2 + a_3 = pi) and r = tan(R/2); its own local box around the optimal triangle, where the tables vanish and an
    interval Hessian test closes the argument.
  - In "margin" mode it proves the stronger bounds S_0, S_2, S_3 > 4.9e-6 on the whole domain, S_1 > 1e-9 outside the local box,
    and S_1 >= |z - z_0|^2/1024 inside it.

How to run
  bash code/run.sh        (single-threaded; it lowers its own priority and caps its memory)
  It checks frozen/ against FROZEN.sha256, builds checker, padded and tests with g++ (C++20) and make, runs both programs in
  ordinary and margin mode, then the unit tests (tests.py drives the compiled tests), and ends with "All checks passed".
  Requirements: g++ with C++20, GNU make, Python 3 (run without -O).

Note
  FROZEN.sha256 here lists the two data files only. The original run also hashed two notes that are not part of this package.
