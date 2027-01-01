# Checks for The Betke-Henk-Wills inequality in dimension four

## Complete verification

From this directory on a 64-bit Linux system run

```
nice -n 10 bash check.sh
```

This requires Bash, Python 3.10 or later with its standard library, and
G++ with C++17 and signed `__int128`. The checked environment used
Python 3.14.4 and G++ 15.2.0. No numerical library, optimiser or network
access is needed. Keep assertions enabled in both languages. The script
sets a soft virtual memory limit of 1.5 GiB and creates a temporary
directory here for the executables and tables. It removes this directory
on exit. The result should be exit status zero, ending with

```
constructed 7878746 rows
verified 8194 integer models and 22024 nodes
All checks passed.
```

The computation is a finite part of the proof. The paper supplies the
geometric implications, including the two small shortfalls in the plane
table. Some lines report deliberate failures of stronger or weakened
tests. These controls are described below.

## Individual checks

The following commands can be used instead of the script. Start in this
directory. The first four Python commands are independent of the C++ tables.

```
unset PYTHONOPTIMIZE PYTHONPATH
ulimit -Sv 1572864
nice -n 10 python3 -B -S planes.py
nice -n 10 python3 -B -S openings.py
nice -n 10 python3 -B -S column_checks.py
nice -n 10 python3 -B -S verify.py trees.gz
```

For the remaining checks, keep the two generated text tables in the
working directory. The following uses a fresh directory so the tables
can be inspected afterwards.

```
src=$PWD
mkdir inspect
cd inspect
export TMPDIR="$PWD"
nice -n 10 g++ -std=c++17 -O3 -Wall -Wextra "$src/growth.cpp" -o growth
nice -n 10 g++ -std=c++17 -O3 -Wall -Wextra "$src/paired.cpp" -o paired
nice -n 10 ./growth > growth.txt
nice -n 10 ./paired > pair.txt
nice -n 10 python3 -B -S "$src/crosscheck.py"
nice -n 10 python3 -B -S "$src/multiple.py"
nice -n 10 python3 -B -S "$src/solo.py"
nice -n 10 python3 -B -S "$src/small.py"
cd "$src"
```

### Plane and slice checks

* `planes.py` implements the three polygon types in Section 3. Its columns
  give the modulus, target, minimum for nonparallel planes with large
  intersection and the parallel minima at distances q and 2q. It checks
  every modulus from 3 to 13. The entries below target are 8 against 10
  and 19 against 20, both at distance q for two cyclic triangles. The
  script checks their individual height bounds. The shared-class argument
  in the paper completes them.
* `openings.py` checks primitive rows in the rectangles of Section 5
  through q = 17 and the second largest count through q = 9. For the
  two-lift argument of Section 6 it tests extreme coordinates and all
  candidates between them. Expect the rectangle pass line and 286 and
  404 endpoint pairs at six and seven.
* `paired.cpp` evaluates the three half-interval estimates in Section 7.
  It enumerates sorted band sizes, matches and unmatched directions. It
  prints 14982 rows of `q k i j e` with i at most j. The lower bound for
  the whole integral is e / 200000. Expect 392920 pairs of lists and
  10277388 partial matchings on standard error.

### Spanning sections and the remaining lists

* `growth.cpp` implements Section 9. For each eligible q below 256 and
  gap from 1 through 7 it tests both width parameters. It bisects the
  increase interval or emits bounds at every individual increase as
  specified there. A line of `growth.txt` is `q s b i V p`, where b = q
  for several spanning sections and b = s + 1 for one. At increase i
  the lower bounds are V / 1000000000 on volume and p on occupied
  classes. Expect the following on standard error.

```
3454 profiles, 21874 rows, 52864 interval tests, 0 failures
```

* `crosscheck.py` uses `growth.txt` alone. It repeats all 308 rows for
  (4,5) and (5,6) using all eight terms of the cut-box formula and
  arbitrary precision integers. For each list length and totals of
  increase and count it minimises volume by appending one entry, with
  repetitions, without ratio pruning. At lengths 2 through 6 the maxima
  are 60, 53, 0, 0, 0 and 83, 69, 0, 0, 0 where zero means no list.
  Suppressing all growth updates lets the two-section maximum reach 182
  at five. This is a redundant check. It covers only these 308 rows.
  The other 21566 rows and all 52864 interval tests are computed by
  `growth.cpp` alone. An error there that affects only these, such as a
  wrong direction of rounding, can pass `check.sh`. For them the
  directions of rounding given in Section 9 of the paper have to be
  checked in the program text.
* `prices.py` is imported by the next three programs. It checks the
  ranges of both tables and implements the class prices, recurrence and
  lower area bounds. It uses 6000000 units per unit of cost qU. The
  costs from the pair table are exact multiples of this unit. Fractions
  are used for volume allowances.
* `multiple.py` handles several spanning sections at the reserved
  consecutive pairs from six through 21. Expect 2078, 2743, 2586, 2801,
  2325 and 718 lists through eleven and zero thereafter. The keys
  `I`, `middle`, `far`, `third` are the four differences in Section 10.
  All are negative. The control at six allows ten in the increase test
  and gives +1 instead of -1.
* `solo.py` handles one spanning section at the reserved consecutive
  pairs from six through 17. Its columns `H`, `classes`, `simple` and
  `area` are the first four tests of Section 11. Sum `direct`, `price`
  and `combo` for the last column. Missing keys mean zero. Every regular
  line ends in `left []`. Removing just the product term in the midpoint
  bound at six leaves `[(40, 'narrow mid?')]`.
* `small.py` first treats the remaining gap-two profiles in Section 10.
  Only q = 5 and 7 leave lists, respectively 67 and 219, with upper
  differences -18/5 and -29. For Section 12 it checks prices, covering
  planes, parity bounds, the initial single-section estimates at five
  and the final cost after the two column bounds. The two-section and
  three-section list counts are 368 and 440 at four and 721 and 643 at
  five. At five the residual volume for total increase at least 82 is at
  most 13683368 billionths. The final minimum is 126 at 83. As controls,
  dropping the parity restriction leaves D = 11, 17 at four, allowing
  total increase 79 in the volume test loses the 1/30 bound, and changing
  11/13 to 17/20 leaves 83 in the final price test.

### Projected columns and trees

`verify.py` reconstructs every list and integer system of Section 13.
`shadows.py` constructs the triangle cases and supplies the hull and
maximal clique routines. `cross.py` constructs the six cases with two
misses, including the boundary and witness tests. In `columns.py` the
variable order is p, f, y, a, with sorted sites and with bases in order
of first occurrence. The panel only forces positive lower bounds on p.
The real-site set forces a = 1. The triangle cases at five allow the
full vertical plane count of 25. `exact.py` supplies the row and box
container. Its optimisation methods are unused by the verifier.

The gzip stream contains only ASCII trees in preorder, one per system.
The order is the seven triangle rows of the first table in Section 13
followed by the six columns of the second. Within each type, lists are
in decreasing size then lexicographic order, as generated by the code.
The triangle counts are 130, 16, 388, 358, 38, 38 and 20. The other
counts are 457, 1073, 1221, 941, 2149 and 1365. A line `B i k` splits
integer variable i at k, lower child first. A line `L r w ...` is a
sequence of pairs of row numbers and nonnegative integer multipliers.
Both kinds of indices start at zero. Each leaf must give a strict upper
bound below 1000000000 for the objective scaled by this factor, using
the current variable bounds. The verifier requires every tree and
the end of the stream. Its controls reject an empty multiplier list
at the first root, an out-of-range split and a negative multiplier.

`column_checks.py` is a separate set of controls. At four and five it
tests 672 and 1700 interval interpolations, and 36 and 72 assignments
from actual lattice solids and orders. Omitting the full-base correction
fails 200 and 448 times. Requiring five times the overlap fails 22
times at five. Capping site marks at q fails in both sets of examples.

## Optional certificate generation

Verification uses the supplied `trees.gz`. To search for trees anew,
the following additional command sequence can be run in this directory.
Choose a fresh output name. Generation uses NumPy and SciPy, including
SciPy's private HiGHS interface. The tested versions are NumPy 2.5.2
and SciPy 1.18.0. That interface and the selected LP solutions can vary
by installation. No floating point output is trusted by the verifier.

```
unset PYTHONPATH PYTHONOPTIMIZE
ulimit -Sv 1572864
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1
export TMPDIR="$PWD"
nice -n 10 python3 -B generate.py rebuilt.gz
nice -n 10 python3 -B -S verify.py rebuilt.gz
```

`generate.py` calls `triangle4.py`, `triangle5.py` and `pair5.py` in
order, using the integer checks in `exact.py` before writing each leaf.
Each of these three modules can also be run with `nice -n 10 python3 -B`
and its filename, in the same environment, to search that part alone
without saving a stream. Expect 146, 842 and 7206 models respectively.
At four the generator also finds a violation of a relaxation omitting
the two interpolation tests and rejects boundary radius 16. A new
stream can have different node counts. The supplied stream has 22024.
