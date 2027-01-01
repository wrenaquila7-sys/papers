# Verifying the finite claims

Run the following command from this directory.

    python3 verify.py

Requirements are Python 3.10 or later with python-flint, and GNU C++
with C++20 and signed 128-bit integers. The run recorded here used
Python 3.14.4, python-flint 0.9.0 and g++ 15.2.0. The phase check uses
only the standard library. No network access, external data or
floating-point optimizer is needed. The driver compiles each program
with

    g++ -std=c++20 -O3 -Wall -Wextra -ftrapv

and the flags in the tables below, into a temporary directory that it
removes afterwards. Assertions and signed overflow trapping must stay
on. fixed.h refuses to compile when NDEBUG is defined, and the driver
refuses to run when Python assertions are disabled. The control on the
table reader expects the program to be stopped by the abort signal,
with the assertion message of the GNU C library. The driver limits the
core dumps of the programs it starts to one byte where the hard limit
of the system allows this.

The driver runs the seven Python checks, then builds and runs the eight
interval trees, and then runs twelve negative controls. It requires
status zero and a specified last-line prefix for each Python check,
also checking all three phase balances. For each positive tree it
checks status zero, the flags and the exact node, depth and leaf counts. Every
control must fail in the recorded way. An unexpected success, a crash
or a different failure fails the run. The complete standard output of
a successful run is in verification.txt.

## Expected output

A successful run has exit status zero. Its last line is

    Verification of 7 Python checks and 8 trees, and 12 controls PASS

The first lines give the date, the tool versions and the SHA-256 of
the listed inputs. The driver reports these hashes without comparing
them. The proof checks use integers, exact fractions or Arb balls.
The driver also uses float to check the sign of a printed score in
one negative control. Times vary. The tree counts are deterministic
for the stated build.

## The table

table.dat has 39 rows. Each row gives the knot 10^4 T and then the
eight weights g3, g4, g4', g4'', g5, g5', g6, g7 of the paper, in this
order and in units of 10^-6. The prices are interpolated linearly
between knots. The g6 entries at T = .8875, .9 and .9125 are read and
range-checked, and then replaced by the exact values given in the
paper. The reader in prove.cpp and charge.cpp checks the knot order, the
first row, the signs of g4', g4'', g5', g6 and g7, and 6 g7 >= 7 g6 at
every knot after the replacement. In the code the weights of a row are
indexed 0 to 7 in the same order.

## The interval trees

The local inequality and its variants are checked by two programs.
prove.cpp checks part (a) of the proposition, labels 3, 4, 5, 6 with at
most four fives, and with -DCHECK_SEVEN the inequality of the remark
with labels 3, 4, 6, 7 and no quota. charge.cpp checks parts (b) to
(g). It proves S > FLOOR/1000 whenever some edge has T <= LOW_MAX/1000
or some edge has T >= HIGH_MIN/1000, for any labels 3, 4, 5, 6, and
with at most five fives under -DFIVE_ONLY. With FLOOR = 0 the
inequality is strict except that the body-centred cubic tetrahedron
with its correct labels may attain equality. When a box fails the plain
test, -DTILT splits it into the cases of one qualifying edge and adds a
nonnegative multiple of the difference between that T and the cutoff,
as described in the paper. -DFOUR_SHORT restricts to tetrahedra with
T(1) <= .75, T(4) <= .925 and T(6) <= 1.10. Every run uses
-DMINLEN=650, that is, all T >= .650, and covers every tetrahedron of
circumradius at most one in the normal form of the paper. Every program
reads table.dat on standard input.

| Part | Run | Source | Flags besides -DMINLEN=650 | Statement |
| --- | --- | --- | --- | --- |
| (a) | local | prove.cpp | none | S >= 0 with at most four fives |
| (b) | short763 | charge.cpp | -DLOW_MAX=763 -DHIGH_MIN=1501 -DFLOOR=0 -DTILT | S > 0 if some T <= .763 |
| (c) | long1200 | charge.cpp | -DLOW_MAX=649 -DHIGH_MIN=1200 -DFLOOR=0 -DTILT | S >= 0 if some T >= 1.2 |
| (d) | short750 | charge.cpp | -DLOW_MAX=750 -DHIGH_MIN=1501 -DFLOOR=4 | S > .004 if some T <= .75 |
| (e) | three-bounds | charge.cpp | -DLOW_MAX=750 -DHIGH_MIN=1501 -DFLOOR=440 -DTILT -DFOUR_SHORT | S > .440 if T(1) <= .75, T(4) <= .925, T(6) <= 1.10 |
| (f) | five | charge.cpp | -DLOW_MAX=1501 -DHIGH_MIN=0 -DFLOOR=-110 -DFIVE_ONLY | S > -.110 with at most five fives |
| (g) | six | charge.cpp | -DLOW_MAX=1501 -DHIGH_MIN=0 -DFLOOR=-220 | S > -.220 |
| remark | seven | prove.cpp | -DCHECK_SEVEN | S >= 0 with labels 3, 4, 6, 7 |

Each successful run ends with the two lines

    BODY nodes N depth D sec X leaves Excluded Local Affine
    direct Direct

where X is the CPU time reported by the program and the last four
words stand for the leaf counts described below. The first line of the
output repeats the flags, and every 200000 nodes a progress line gives
the node count, the CPU time, the current level and the number of local
leaves so far. The expected values and the CPU seconds of the run in
verification.txt are as follows.

| Part | Run | Nodes | Depth | Excluded | Local | Affine | Direct | CPU seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| (a) | local | 1324703 | 99 | 3648 | 798 | 654575 | 3331 | 167.79 |
| (b) | short763 | 333635 | 50 | 5295 | 7102 | 151090 | 3331 | 45.60 |
| (c) | long1200 | 1075581 | 99 | 3848 | 9935 | 520677 | 3331 | 141.25 |
| (d) | short750 | 465933 | 69 | 8612 | 25967 | 194791 | 3597 | 54.23 |
| (e) | three-bounds | 9335 | 34 | 123 | 2460 | 2085 | 0 | 1.77 |
| (f) | five | 105159 | 39 | 376 | 0 | 51205 | 999 | 16.00 |
| (g) | six | 32475 | 29 | 100 | 0 | 15695 | 443 | 5.77 |
| remark | seven | 167145 | 46 | 1450 | 2556 | 74514 | 5053 | 22.23 |

The leaves are of the following kinds.

* Excluded leaves contain no admissible tetrahedron, by the necessary
  conditions on the coordinates and the determinant, the bound from the
  Schur complement of the lower two by two block, or the cut
  3 delta - 2 y.c + y.M y >= 0 for the vector y chosen by the program.
  Under -DFOUR_SHORT the boxes with B > 1.10 are counted here as well.
* Local leaves lie inside the box around the body-centred cubic
  tetrahedron, with |A - .6|, delta, w, p, q and |r| at most .0001,
  which near.py handles. In the seven run the same column also counts
  the boxes on which every dihedral angle is at least 2 pi/7. There
  G7 >= G6 on every edge, so the run of part (a) covers the box. In
  charge.cpp the same column also counts the irrelevant leaves, on which
  no edge can satisfy the hypothesis. With a positive floor the cutoffs
  are checked at compile time to make the box around the body-centred
  cubic tetrahedron irrelevant as well.
* Affine leaves pass the quick affine test or the test at all 64
  corners, possibly after splitting the hypothesis by qualifying edge.
* Direct leaves lie near the flat end and are certified directly, with
  one common interval for the square root of the determinant in all six
  angles.

Every node is either a leaf or has two children, and the programs
assert that the number of nodes plus one is twice the number of leaves.
The driver runs near.py once. A tree may rely on it for a box
contained in the reference neighbourhood. The positive-floor cutoffs
make that neighbourhood irrelevant, and the runs for (f) and (g) have
no local leaves. The seven run also uses part (a). These
dependencies are the reason for the order of the runs in verify.py.

The walk splits a box into both closed halves of the coordinate with
the largest weighted width, with weights 3, 13, 2, 2, 2, 2 on the
coordinates A, delta, w, p, q, r. The walk is depth first. It stops at
the first box that is not certified if that box is at a level above 122,
if the coordinate to be split has width below two units, or if more
than 8,000,000 nodes have been visited. It then prints the line STOP
with the level and the box, prints INCOMPLETE in place of BODY and exits
with status 1. Box endpoints are integers in units of 10^-15.

## The Python checks

| Command | What it checks | CPU seconds |
| --- | --- | ---: |
| python3 domain.py | the transition of five-fan domains at L* | 0.07 |
| python3 square.py | the shapes and fan completions of the first ceiling | 0.06 |
| python3 rectangle.py | the shapes and fan completions of the second ceiling | 0.07 |
| python3 example.py | the intermediate tetrahedron with tau = .764 | 0.05 |
| python3 regular.py | the regular tetrahedron of circumradius one | 0.05 |
| python3 phase.py | the periodic counts for the body-centred cubic lattice, A15 and C15 | 0.10 |
| python3 near.py table.dat | the neighbourhood of the body-centred cubic tetrahedron | 0.06 |

* near.py works with Arb balls at 125 bits on the box above, with delta,
  w, p, q and r allowed in [-.0001, .0001]. It checks the central table
  entries exactly. The sums g4 + g4' + g4'' at T = 1.175, 1.2, 1.225 must
  lie on one line through .304853 at T = 1.2. It also checks the zero
  entries and the sign and size bounds on the neighbouring weights that
  the comparison of labels uses. On the box the winning prices, label
  four on the two principal edges and label six on the other four, stay
  below .002. The script checks angle differences that, multiplied by
  those bounds on the weights, put every other price of labels 3, 4, 5
  and 6 above .002. Seven is covered by six, since G7 >= G6 when the
  angle is at least 2 pi/7 and g7 >= 7 g6/6. Finally it bounds the
  derivative in delta below by about 12.6 over the box, adds the bound
  from the sphere constraint and checks strict diagonal dominance of the
  corrected half Hessian in A, w, p, q, r. The last line gives the five
  row margins. The smallest is .0474348, in the row of p. The value zero
  and the vanishing gradient at the body-centred cubic tetrahedron are
  proved in the paper. The script does not compute them.
* example.py works at 160 bits. It reads table.dat and evaluates the
  tetrahedron with tau = .764 and delta = .00772 from the paper. The
  edge with T = tau gets label six and the other five edges get label
  five. The script checks .75 < T < .775 on that edge and 1 < T < 1.1 on
  the other five, the position of each angle relative to the breakpoints
  of the clip functions it uses, and that the score is negative. The
  printed score is below -.0006407. In its output tau appears as s.
* regular.py works at 200 bits. It reads the row T = 1 of table.dat and
  evaluates Y and the prices of labels 3, 4, 5, 6 at the dihedral angle
  arccos(1/3). It checks that no angle lies on a breakpoint of a clip
  function, that G5 < 0 < G6 < G4 < G3, and it encloses the least scores
  with six, five and four labels five, about -.2047, -.0377 and .1292.
* phase.py uses integers and exact fractions only. It treats the
  body-centred cubic lattice, labelled BCC in its output and in
  phases/BCC.dat, and the structures A15 and C15. For each structure it
  checks that every listed simplex is a strict Delaunay cell, by testing
  the representatives of every site coset that bracket the circumcentre,
  that the volumes fill the period, that all T are at least .650 and
  that every edge degree is 4, 5 or 6. It then prints the cell types with
  their numbers of five-valent edges, computes C, J and E and asserts
  2(C - J) + 220 J >= 55 E. The balances are 0, 3532 and 2016.
* square.py and rectangle.py check, with Arb balls at 150 and 144 bits,
  the numerical comparisons behind the two ceilings, d <= 1.448422065016
  at separation sqrt(10/7) and d <= 1.462422212083 at separation
  sqrt(8/15). square.py checks the new distances and the new circumradii
  of the completions, at the limit for the two fans that depend on h.
  For the long edge of the first tetrahedron it also checks the
  emptiness conditions that are not implied by symmetry. The remaining
  emptiness conditions of the first ceiling are proved in the paper.
  rectangle.py checks the new distances, the new circumradii and the
  emptiness conditions of its four limiting fans of degree six, except
  for the pair of old vertices whose rays coincide in the limit, which
  the paper treats by an argument.
* domain.py checks, at 160 bits, the threshold
  L* = 2 sqrt((9 - 3 sqrt 3)/(13 - 3 sqrt 3)) = 1.3963270764..., the
  bounds used for the exclusion above it, and the comparisons for the
  flat-limit example at L*. Its comparisons for the explicit version at
  separation 1.4, which involve the constants .0015, .88, 1.397, .006,
  .0014 and .00067, are not used in the paper. The same script also
  checks 25 sqrt 5/27 < 2.08, which the paper uses for the tetrahedra
  that can have a deficit.

## Negative controls

Each control uses the packaged programs unchanged. Only a compile flag,
a copy of an input file or the parameters of a function differ.

| Control | Change | Expected failure | Nodes | CPU seconds |
| --- | --- | --- | ---: | ---: |
| control-example-763 | example.py with tau = .763, delta = .00772 | score +.0015718, final assertion | | 0.10 |
| control-phase-missing-cell | last cell of A15.dat removed | volume sum | | 0.05 |
| control-phase-nonempty-sphere | first cell of BCC.dat replaced by (0,0,0), (8,0,0), (0,8,0), (0,0,8) | empty sphere | | 0.05 |
| control-table-near | g4' at T = 1.2 raised by 10^-6 | central sum in near.py | | 0.09 |
| control-table-seven | g7 at T = 1.2 lowered by 10^-6 | 6 g7 >= 7 g6 in the table reader | | 0.00 |
| control-table-tree | g4' at T = 1.2 lowered by .01, run of part (a) | STOP at level 123 | 288525 | 31.59 |
| control-five-fives | charge.cpp with -DLOW_MAX=1501 -DHIGH_MIN=0 -DFLOOR=0 -DFIVE_ONLY | STOP at level 123 | 993131 | 114.55 |
| control-cut-764 | part (b) with -DLOW_MAX=764 | STOP at level 123 | 266773 | 34.94 |
| control-short750-floor12 | part (d) with -DFLOOR=12 | STOP at level 123 | 627195 | 62.64 |
| control-five-floor-100 | part (f) with -DFLOOR=-100 | STOP at level 123 | 60726 | 8.08 |
| control-six-floor-190 | part (g) with -DFLOOR=-190 | STOP at level 123 | 28231 | 4.36 |
| control-three-bounds-floor600 | part (e) with -DFLOOR=600 | STOP at level 123 | 15827 | 1.79 |

The driver requires the exact STOP line and the exact counts of every
stopped tree. The stopping boxes are as follows, rounded to six
decimals in the coordinates A, delta, w, p, q, r.

| Control | Stopping box |
| --- | --- |
| control-table-tree | .599121, .000000, .000000, .000000, .000000, -.001041 |
| control-five-fives | .859375, .004323, .037843, .000000, .000000, -.119532 |
| control-cut-764 | .919800, .007687, .098013, .000000, .000000, -.161178 |
| control-short750-floor12 | .375000, .017576, .002776, .135467, .076562, .083320 |
| control-five-floor-100 | .936768, .004481, .052368, .000000, .000000, -.120339 |
| control-six-floor-190 | .968750, .001187, .002777, .000000, .000000, -.060156 |
| control-three-bounds-floor600 | .827392, .049203, .164892, .087500, .077392, -.087500 |

What each control shows:

* control-five-fives and control-cut-764 must stop, because the
  statements they test are false. The tetrahedron of example.py has five
  edges labelled five, all T strictly between .763 and 1.2, one T equal
  to .764 and a negative score. The cut control stops close to that
  tetrahedron, which has A = .925479, delta = .00772, w = .100202,
  p = q = 0 and r = -.161479.
* control-example-763 repeats the construction of example.py with
  tau = .763. All intermediate assertions pass and the score is
  positive, as part (b) requires. The final assertion of the script then
  fails.
* The four controls with raised floors test only the search. Each run
  stops, and a stop alone gives no information on whether the raised
  statement holds. For the floor -.190 of part (g) the raised statement
  is in fact false, by the regular tetrahedron of regular.py.
* The three table controls show that the table is read and checked.
  near.py rejects a change of one unit in a central weight g4'. The
  table reader in prove.cpp aborts with an assertion when g7 at
  T = 1.2 is lowered by one unit, since the table has
  6 g7 - 7 g6 = 10^-6 exactly at that knot. Lowering g4' at T = 1.2 by
  .01 spoils the first-order condition at the body-centred cubic
  tetrahedron, which depends on the central sum .304853. The run of part
  (a) then stops just outside the box handed to near.py.
* The phase controls show that phase.py checks both the volume sum and
  the empty spheres. The first stops at A15 after the body-centred cubic
  lattice passes, and the second stops at the first cell of BCC.dat,
  whose circumsphere is centred at the site (4,4,4).

## Runtimes

The run in verification.txt took 750.08 elapsed seconds and
745.90 CPU seconds on an AMD Ryzen 7 9850X3D, at reduced priority on
a loaded machine. The eight trees used 454.64 CPU seconds, the twelve
controls 258.24, the sixteen compilations 32.31 and the seven
Python checks 0.46. The times in the tables are child CPU times
measured by the driver. Every tree used less than 8 MiB of resident
memory. No timing threshold is used anywhere.

## Running the parts separately

Each of these commands should return status zero.

    python3 domain.py
    python3 square.py
    python3 rectangle.py
    python3 example.py
    python3 regular.py
    python3 phase.py
    python3 near.py table.dat
    g++ -std=c++20 -O3 -Wall -Wextra -ftrapv -DMINLEN=650 prove.cpp -o local
    ./local < table.dat

The other trees are built the same way, from the source and with the
flags in the first table. A control on a tree is built with the flags
in the control table and returns status 1.

## The programs

* table.dat is described above.
* fixed.h gives closed intervals with integer endpoints in units of
  10^-15, products with 128-bit intermediates, directed integer division
  and checked integer square roots.
* jet.h gives first-order Taylor models in the six coordinates with an
  absolute error term, pi, the constants of the score, the arctangent by
  a degree-39 alternating polynomial after one half-angle reduction, and
  the dihedral angle from its numerator and denominator.
* weights.h reads the table and gives the prices, the affine lower
  bounds for each edge and label, and the label test at the 64 corners
  with at most four fives, or with no quota in the seven run. local.h is
  the same file except for the label test. It allows all six fives, or
  at most five under -DFIVE_ONLY.
* prove.cpp contains the box test and the walk. The box test first
  shrinks the box by necessary conditions only, then tries the direct
  test at the flat end, then the first-order enclosures of the six angles
  and the score, the cut and the affine label test. charge.cpp is the
  same program with the floor, the cutoffs, the irrelevance test, TILT
  and FOUR_SHORT added.
* example.py and regular.py read table.dat and write out the prices
  with their clip functions. near.py reads it and uses the prices in
  their affine form, since the clips are inactive on its box.

## Building the paper

From a clean directory containing main.tex, use pdfLaTeX with the
packages in the preamble. The passes resolve the cross-references.

    export SOURCE_DATE_EPOCH=1798329600
    export TZ=UTC
    pdflatex -file-line-error -interaction=nonstopmode -halt-on-error main.tex
    pdflatex -file-line-error -interaction=nonstopmode -halt-on-error main.tex
    pdflatex -file-line-error -interaction=nonstopmode -halt-on-error main.tex

Two clean builds using pdfTeX 1.40.29 (TeX Live 2026) produced
byte-identical PDFs. The second and third passes in both builds
were warning-free. The SHA-256 of main.pdf is

    91482334e40a8df707a9042eb291ae722f764d15206a72aef09307a47e9f3eb8
