# Verifying the six-site bound

These files accompany *The thinnest ball covering in three dimensions
with at most six sites per period*. Theorem 1 includes rigidity.
Proposition 1 requires two independent vectors of the specified period
lattice spanning area at most 4.35 for unit balls. Its checks are
included below.

## Running the verification

From this directory, on GNU/Linux, run

    set -eu
    unset PYTHONOPTIMIZE
    python3 -B verify.py all >../replay.out 2>../progress.log
    python3 -B tables.py <../replay.out >../tables.txt
    diff -u verification.txt ../tables.txt

The first Python command runs all the computational checks. Each constituent driver
checks the status of its programs. A successful run finishes with PASS
followed by the group names. The second command checks completion
markers, selected input ranges and failure counts and extracts the
principal tables. Keep standard output and standard error separate.
The latter includes timings, progress, statistics and some successful
tests with zero failures. After an interruption rerun the affected
group. Partial transcripts cannot certify completion.

The comparison with verification.txt is an additional check against
reference counts, assembled from individual runs in the order of the
driver. The output can depend on the compiler and on the floating
point proposals which lead to successful exact inequalities. Check
any discrepancy. The programs do not use the reference counts in
this file as proof inputs.

The reference environment has x86-64 with POPCNT, Bash, GNU
command line tools including awk, sed, grep and cmp, GNU C++20
(g++ 15.2.0 with libstdc++, signed 128-bit integers,
overflow builtins and the undefined behaviour sanitizer), Python
3.14.4 and python-flint 0.9.0. Use Python 3.10 or later with python3
and the package in the same environment. Only the density group
requires python-flint. For example, to check the environment run

    python3 -c 'import sys, flint; print(sys.version, flint.__version__)'
    g++ --version

Keep assertions enabled in both languages. Use a temporary filesystem
permitting execution. Allow several hours on one core, about 2 GiB of
memory and about 1 GiB of temporary disk space. The driver runs one
program at a time. It copies the inputs into a fresh temporary directory
per group and removes generated files afterwards. No network access,
optimisation software or precompiled binaries are needed for replay.

Any of the following commands can be run on its own. Multiple names
may also follow verify.py. Each path in the last column is relative
to the indicated directory and gives the exact command file, with
the compiler flags, program names, arguments and data flow. Python
scripts are run with python3 -B. The drivers use their own directories
for working files. Run them through verify.py to keep the sources clean.

| Command | Paper sections | Programs in execution order |
| --- | --- | --- |
| python3 -B verify.py base | 1-13 | base.py all --sizes |
| python3 -B verify.py local | 15 | six/replay, independent/replay, independent/five, lone/replay, qfive/replay, high.py, simplex/replay |
| python3 -B verify.py low | 15 | sections/low |
| python3 -B verify.py spanning | 15 | sections/weaker |
| python3 -B verify.py polygons | 18-19 | In sections, sweep/replay, seven/replay, columns/replay, more/replay, twelve, bands |
| python3 -B verify.py rows | 20 | In sections, layers/replay, three/replay, three/more |
| python3 -B verify.py density | 14, 16-17, 23 | In chambers, refs/check, wedge.py, rates.py, shared.py, short.py, vertical.py, combine.py, seven.py, surface_stats.py, outside.py, byphase |
| python3 -B verify.py fans | 19, 21-23 | In chambers, five, sixband5, many, rims, disks, annuli, puncture |
| python3 -B verify.py seven | 25-26 | chambers/sevenstrip/replay |

For example the last command verifies the additional seven-row
calculations. The complete proof of Proposition 1 also uses the
layer, sweep, small chamber and band results in earlier sections.
The directory sections/seven concerns **seven corners of a polygon**.

## Small periods and flat blocks

The base calculations can also be run directly in three parts.

    python3 -B base.py old
    python3 -B base.py five --sizes
    python3 -B base.py six --sizes

Here six denotes Theorem 2, the intermediate all-flat rainbow case.
The files base.txt and sizes.txt record the original output with the
size comparisons listed separately. The default base group includes
all three parts and the size comparisons. The largest table in this
part has 2,769,008 rows and takes about 69 MiB.

## Main checks

| Part | Counts to look for |
| --- | --- |
| old | Three tight four-site column comparisons, all at T = 24 |
| five, rainbow | 47,241 size patterns, 143,028 complete lists, one tight at T = 30 |
| five, columns | 8,963 graphs, 1,427,273 final comparisons, one tight at T = 30 |
| six, all-flat rainbow | 103,727 complete lists, 36,715 rank exclusions, 67,009 strict comparisons, three tight at T = 36 |

The geometric reductions and the passage from a tight uniform
comparison to the equality statement are proved in the paper. The
counts describe stages of the searches. They need not count distinct
coverings. Candidate triangles and tetrahedra can satisfy all the
encoded incidences without being geometrically realisable.

### Earlier results and small calculations

* three.py is check.py from the
  [three-site paper](https://github.com/wrenaquila7-sys/papers/tree/main/papers/new-ball-covering-three-sites/anc).
  The subdirectory four contains the scripts and verification.txt from
  the [four-site paper](https://github.com/wrenaquila7-sys/papers/tree/main/papers/new-ball-covering-four-sites/anc).
  The old part runs the former and checks the full output of the latter,
  including its three controls, against four/verification.txt. These
  checks include the four-point estimate, the tangent plane in the
  three-layer estimate, the parity table and the four-site column
  computation used in Sections 3, 4 and 9.
* arithmetic.py tests rational inequalities for the layers and lists the
  possible triples of valences in Section 2 before the sine test. Its
  displayed decimal is for information. The comparisons use fractions.
* witness.py uses the first window generated by win.py. In units of
  2/sqrt(5) it lists the fourteen bcc neighbours of the origin and
  the 24 tetrahedra there. It checks the two index-five examples in
  Section 9 and the two index-six examples at the end of Section 13.
  The latter use the basis coordinates ((y+z)/2,(x+z)/2,(x+y)/2).
  These small checks are part of the five command.
* fivefaces.py, run by the six command, forms the weighted matrices of
  Section 12 with exact fractions. It checks all 56 choices of five
  out of eight corners, the five types of four-subsets used to cover
  them and the other local determinant bounds. The ratio printed is
  the resulting upper bound on the squared volume.

## Five colours with rainbow tetrahedra

The programs here are in rainbow. Pairs are in lexicographic order
01, 02, 03, 04, 12, 13, 14, 23, 24, 34. The ten digits in a row of
counts.dat from counts.cpp are the block sizes in this order. The
program testmain.cpp runs once for each possible reference block.

| Argument | Block on 01 | Complete lists | Tight |
| --- | --- | ---: | ---: |
| 4 | simplex | 6630 | 1 |
| 5 | pyramid | 47496 | 0 |
| 6 | prism | 0 | 0 |
| 8 | octahedron | 88902 | 0 |

1. triple.cpp constructs the possible sets of offsets for the other
   blocks. V encodes (x,y,z) as x+64y+4096z with balanced remainders
   for x and y. The reference coordinates have magnitude at most one.
   A permitted within-block difference has coordinates at most two
   in magnitude and a cross product of two such differences at most
   eight in each coordinate. For matching, one may take a block with
   least offset zero. Shifting the other block to give an identity
   moves it by at most five in each coordinate. In fact every offset
   in the shifted block is within two of a difference of the first
   block and the reference block. This gives a bound of five on the
   shifted coordinates, ten on their differences across two matches
   and twenty on differences of the resulting candidates.
2. match.cpp enumerates relative translations by the identities at
   01. The recursion sub tests subsets of identities of the required
   size. rates.cpp distinguishes types 4 and 7 for the simplex and
   parallelogram and 6 and 8 for the prism and octahedron. It chooses
   a reference and a permutation by the lengths of the match lists.
3. test.cpp joins two matches and then combines the three joins.
   partial.h checks costs on four colours. In Graph::pack, for n
   required candidates among N the combined cost is 9n+12(N-n)
   for triangles and 16n+24(N-n) for tetrahedra. The remaining
   candidates are charged four per edge. The code keeps the individual
   constraints when n = N.
4. core.cpp checks symmetries of the reference, disjoint flat pairs,
   triangle support and deletion. finish.h uses states -1, 0, 1 for
   rejected, undecided and required tetrahedra. It branches after
   propagating the degree, face and missing-colour constraints.
   At completion uniform counts edge occurrences in the selected
   tetrahedra. Reweighting proves strict exclusion for 26 lists.
   The tight pattern is 4334343443.

## Five colours in columns

1. win.py tries the 24 circular orders starting with 0 and the 1,024
   choices of short arcs per order. A circular arc records the set
   of starting points of its gaps. Of 657 windows passing the arc
   tests, 66 remain after changes of basis, representatives and
   colour order. Each line of w.txt has 40 pairs of coordinates in
   the order of Section 8. Bit 4i+2r+k is the slot (r,k) of pair i,
   counting from zero.
2. mix/maps.dat gives 4,423 suggested reductions. Each row contains a
   window index, a smaller index, a permutation of the five colours,
   four entries of a two by two matrix in row order, five changes of
   representatives and a mask. A change (x,y) is encoded as x+16y
   with -8 <= x < 8. cuts.h checks the indices, permutation, determinant
   and image of each slot outside the mask. A graph avoiding the mask
   has therefore already been covered. The completeness of this file
   is immaterial to the proof. Omitting reductions can change the work
   counts checked by the driver.
3. In mix, project.cpp tabulates triples and their triangle incidences.
   head.h constructs consistent triangles and four-cliques. topology.h
   tests the walk sums and needs.h tests the necessary pairs of
   neighbours at vertical edges. usefilter.h applies the remaining
   graph tests. lookup.h identifies equivalent graphs, including the
   determinant-two case. The two fields of graphs.dat are the window
   index and the decimal edge mask E.
4. list.cpp uses star.h to construct link cycles, group them by vertex
   sets and enumerate possible doubles. In the code wall is F and DD
   is the full doubled mask. bounds.h computes degree and clique bounds
   before a double subset is chosen. Of 113,576,989 subsets,
   96,957,166 pass the tetrahedron counts and 22,995,391 also pass
   the first clique capacity test. There are 1,759,140 complete lists
   before the last degree test.
5. Complete::test uses the degree lower bounds on both lifts, with
   each vertical coefficient rounded down in units of 1/1024.
   Twelve lists require an additional height bound alone and one
   requires extra projected edge costs. The tight list has window 0,
   E = 250120350259 and U = F = DD = 77716357650.

### Checking the five-site arithmetic

Floating point is used to look for weights. In rainbow the routines
badpair and Graph::bad form a weighted quadratic form after eliminating
the shifts, then adjust the weights using its inverse. The corresponding
integer proposals use scales 16384 and 8192 divided by the total weight
and by the constraint cost. In mix the routine dual also searches for a
height. The verifier in mix/exact.h scales the projected weights to a
total near 12000 and chooses an integer height weight. It recomputes
the quadratic maximum, rounding the interior value upwards and allowing
both endpoints. The proposed height itself is never used as a bound.
A proposal that gives no certificate leaves the candidate for further
tests. Different floating point implementations could change the
amount of work. The driver checks the reference counts.

For both searches, rainbow/exact.h forms the integer matrix from the
actual rows. Individual weights are checked to be below 100,000,000
and there are at most 60 edges, so the matrix entries fit in signed
64-bit integers. D[mask] is the determinant on the first popcount(mask)
rows and the indicated columns. The expansion and final products use
signed 128-bit integers with overflow checks. The determinant on the
shift block must be positive. In the column test with denominator 1024
the last diagonal entry and the right side of the determinant comparison
both carry that factor. Only the uniform comparison at a complete list
allows zero margin.

## Six colours with all blocks flat and all tetrahedra rainbow

The first fifteen digits of a size record are the sizes in lexicographic
pair order. The final ten characters are indexed by the triples omitting
colour 0, also in lexicographic order. A digit gives the ordinary
partition value lambda and a letter a through d gives a paired partition
with delta from 0 through 3. The two patterns in dense are built in.

| Case | Range of T | Generator | Search |
| --- | --- | --- | --- |
| No four-label block, ordinary | 38, 39 | built in | dense/final.cpp |
| One four-label block, ordinary | 38 to 40 | many/order.py | many/flat.cpp |
| Several four-label blocks, ordinary | 38 to 40 | plane/full.cpp | plane/test.cpp |
| Several four-label blocks, ordinary | 41 to 54 | plane/limited.cpp | plane/strict.cpp |
| Fixed paired partition | 36 to 39 | paired/low.cpp | paired/lowtest.cpp |
| Fixed paired partition | 40 to 54 | paired/order.cpp | paired/plan.cpp |

A block is an eight-bit mask. Bit v represents the binary vector
encoded by v, and translation acts by exclusive or on the bit indices.
Normals are encoded in the same coordinates. In the ordinary triple
tables tr, zero rejects a choice and a positive entry counts one plus
the available identities, subject to the further caps of Section 13.
This convention permits a triple with no faces. In the fixed paired
partition the six internal masks are 84 or 85, with zero added for an
extra edge. The low bit of each crossing label distinguishes the two
sides used for the apex test.

The core.h and select.h files in dense and paired construct the
consistent cliques, delete candidates with insufficient support and
propagate the incidence counts before branching. For each complete
list the face equations are solved in dense/lift.h, plane/large.h or
paired/tight.h. The tree and three periods of Section 13 give eight
free variables. The coefficient rows are reduced by their common
divisor at each elimination. Each reduced entry is at most 10^8 in
absolute value. The next elimination forms differences of two products,
of magnitude at most 2 times 10^16, in signed 64-bit integers. The
final pivots have absolute value at most 1000 and the common denominator
is at most 10000. After clearing denominators and changing variables,
the row entries have absolute value at most 10^6. At most 6T <= 324
occurrences enter the matrix, so its entries also fit in 64 bits.
The determinants and final products again use checked 128-bit arithmetic.
The rank exclusions, strict tests and equalities account for every
complete list. The three tight lists are all in the low range with
a fixed paired partition.

## Second size enumeration and controls

With --sizes, sizes.cpp enumerates all ordered size vectors by deficits
from their maximum entries. It orders vertices by degree only after a
vector is complete, then forms a key for the orbit of the sizes and
partition data. It removes duplicates on the newly generated side
and compares the entire sorted lists. This checks the size reductions
separately from the searches for edges and cliques.

| Case | Ordered vectors | Keys |
| --- | ---: | ---: |
| Five | 98,401,996 | 47,241 |
| Six, ordinary | 190,338,235 | 226,217 |
| Six, fixed paired partition | 35,999,550 | 2,785,447 |

The driver recompiles three searches with -DNEG and requires exit code
3 with a specific failure in each. In the two five-site tests the
numerator 1024 is reduced to 1023 only at the uniform comparison.
The simplex run must fail at 4334343443. The column run is restricted
to graph 250120350259 of window 0 and must fail on the indicated
doubled mask. Both have T = 30. Lowering 36864 to 36863 in the low
paired six-site run must produce a failure at T = 36. An unexpected
success, a crash or a failure elsewhere fails verification.

## Six colours with a spanning block

The local group first fixes a pyramid. The program pairs.cpp includes
the generation of shapes, the five cyclic links, rotations and completion
of open faces. Its final fill row gives 4,776,034 visits and no completed
counterexample. The six-face search compares the actual three surviving
records with independent/survivors. The first torus case is handled by
lone, and the other two records by the two runs of independent/apex.cpp.
The next table of 29 five-face records is regenerated and compared
against qfive/records before the case with seven identities is tested.
The last two commands check the high ordinary sizes and the first 23
ordinary sizes with a single four-label block. The whole of cases.dat
is regenerated before this last restriction is imposed.

The low and spanning groups use sections/star.cpp to produce the cap
table. In the second group valstrong.py checks the symmetry and ordering
of the local records. The additional pair of incident triples is tested
by sections/weak.cpp. The three size streams for the subsequent parity
calculations are generated in place.

| Range | Generator | Consumer |
| --- | --- | --- |
| Paired, 36-39 | sections/pair/low.cpp | sections/pair/audit.cpp |
| Paired, 40-54 | sections/pair/order.cpp | sections/pair/audit.cpp |
| Ordinary with several four-label blocks, 38-49 | sections/naked/order.cpp | sections/naked/weak.cpp |

Here a size digit 5 denotes a spanning block of size four. The digit 4
is reserved for a flat one. The paired search includes all allowed
numbers of spanning blocks in both ranges. The additional enumerator
sections/pair/compare.cpp compares entire sets of canonical decorated
keys in the low range. It scans 35,999,550 ordered vectors. The 12,438
input records represent 12,221 distinct keys. Removing one key must
make the comparison fail. In the summary, a Paired or Ordinary row
lists input records, graphs, graphs after deletion, completions, a zero
counter, rank exclusions and strict comparisons. The last two counts
add to the number of completions.

## Separation, heights and switches

From a clean extraction, start in anc and run the density group.

    python3 -B verify.py density

To run just the two short-edge tests, start in a disposable copy of
anc and run the following command. It builds wedge and tilted before
checking both rows.

    ./chambers/refs/check

The internal invocation in chambers/refs after compilation is

    python3 -B fraction.py 1.21,.715,.665 1,.727,.330

Both rows must end in passes True. The remaining height checks use fractions and
integer rounding. The angular integration and the missing-face
comparison underlie both the six- and seven-site arguments. In
particular the 39 intervals from combine.py and 59 from seven.py
end at height 1.888. The short endpoint is checked in short.py.
For the clipped integral, phased.py supplies rational subdivisions
to phased.cpp. The 768 rows cover both tests from 0.635 to 0.944
in half-height. The program surface_stats.py also checks the input
counts and displacement coefficients for the two surface generators.

The density group includes a second enumeration of the boundary
identifications before adding extra walls. It can also be run separately.

    python3 -B chambers/outside.py

This starts with the exterior permutation. Composing with the forward
step on the boundary gives the cycles of occurrences at the vertices.
The variable at each repeat appears with opposite signs in two exterior
equations. Solve for the integral positions by eliminating leaves of a
spanning forest, with one free coordinate per extra edge. In the essential
annulus include the prescribed pair of opposite windings. The program
compares the full sets up to the symmetries of Section 23. It also checks
the supplied positions for closure and verifies that the gcd of their
two by two minors, including the winding when present, is one.

## Small chambers and bands

The four rows of sweep/replay give the corner count, number of lists,
possible equalities and failures. The script seven/replay checks the
eight- and nine-flip heptagons separately. The three programs in
columns/replay cover small configurations including interior vertices
and winding. The script more/replay handles octagons with ten and
eleven flips and heptagons through 28. The twelve script runs the
rigidity test modulo 1009 and the remaining polygon, interior and
winding tests at twelve flips. The two scripts both check the
sector bound. The bands script treats five orbits and then six,
with paths.py generating the cyclic orders for whole2.cpp.

The later calculation chambers/five tests 49,645 labelled graphs on
at most five colours. Only 1,002 cases reach the last multiplicity
choices in the reference run. The two parts of chambers/sixband5
read the first 22 lines of the rim list. Together they process
540,363 initial cases. Each ends with failed 0.

## Six rows

The first driver generates areas.h and tangents.h from rational bounds
and checks twenty intervals in 4,471,446 boxes. Each output line has
the left endpoint, success indicator 1, number of boxes and time.
Both remaining drivers generate all 52 row words. The first counts
340,409 cases after the rank and preliminary tests. In the second,
sections/three/more runs parts.cpp and selects the lines beginning
with test. It sums field 11 of the 52 total lines and checks that this
equals the number of selected lines. The program final.cpp reads a
whole record on each line, including the last diagnostic field. It
rejects malformed records, read errors and unresolved cases.

The driver checks the number processed by final.cpp (counter 0)
against the number selected. Both are 49,826. Counter 8 gives
1,595,306 final comparisons. Both counts go to standard output and
are checked again by tables.py, along with the producer sum. The
full vector of counters and progress messages go to standard error.
The driver also replaces the first mask on the second selected line
by the word malformed, keeping the line count fixed. Only a parse
failure on line two passes this control.

## Spokes, rims and surfaces

The four parameter triples of chambers/many are wall count, number
of doubled pairs and number of missing pairs. In chambers/rims the
two cut cases are checked separately. The winding case generates
59 pairs of rim orders and 82,063 masks before the turn test.

For each main disk or annulus, the boundary generator feeds one
pattern at a time to floating.cpp or apre.cpp. The first field is
the pattern number. The next 18 fields are cumulative counts indexed
from zero within a fixed group. The last field gives CPU time.
The tables show counters 0, 1, 8, 11 and 14 at the end of each group.
Counter 14 must vanish throughout. The annuli driver explicitly tests
this field in the output pipeline. The extra-label counts of 26,714
and 44,238 occur on essential annuli. The totals for disks and annuli
are 2,285 and 119 patterns, respectively. The punctured torus program
tests three triangulations for each of five numbers of extra spokes.

## Seven rows

In chambers/sevenstrip the JSON files t5.json, six.json, t7.json and
h7.json give trial points and multipliers. The script check35.py
checks the complete index sets and recomputes the rational tangent
bounds for 45, 45 and 48 cases. It replaces the pair (6,6) at seven
steps by four alternatives. The maximum upper bounds are rounded
up in hundred-millionths.

With no boundary the program classes.cpp uses labelled subsets
without taking rotation or reflection orbits. Its first two calls
cover the two area ranges of Section 26. Intermediate open counts
refer to candidates available for extension. Both main calls must
give PASS with 4,207 and 5,026 connected sets respectively. A third
call weakens the second system by using the first lower bound on
area. It must leave an unsettled double and exit with status one.
The driver reports PASS negative control.

## Building the paper

From the directory above this one run

    ./build.sh
    sha256sum --check FREEZE.sha256

The build script sets a fixed source date in UTC and runs three
passes of pdfLaTeX without shell escape in each of two new directories.
It checks the final logs and compares the PDFs byte for byte. It only
needs main.tex and the packages named there. The reference version is
pdfTeX 1.40.29 (TeX Live 2026). A different TeX installation may
produce a different PDF. The manifest covers the source, PDF, build
script and all files under anc.
