# Ancillary files: the computer certificates

This folder contains the programs, inputs and recorded output logs of every computer-assisted step in the proof that a covering of three-space by unit balls whose centres are pairwise at least sqrt2 apart has lower density at least 5 sqrt5 pi/24. A reader can check the recorded logs in seconds and replay every computation. References of the form Proposition 4.5 or Table 8 are to the paper.

All files are plain ASCII text, except the Lean sources lean/*.lean, which are UTF-8 text with mathematical symbols, and lean/AXIOMS.txt, the output of Lean, in which two theorem names contain a subscript zero. The three folders stage1, stage2 and stage3 hold the three stages of the computation (Section 11 of the paper). The folder stage4 holds a second implementation of the search for degrees four and six, which is not part of the proof, the folder example the periodic examples, and the folder lean a Lean formalisation of the hand-proved core of the method, which is replayed separately with its own commands (lean/README.md). Relative paths inside the programs, scripts and manifests refer to this layout, so the folders must stay side by side. The folder coverage holds the tables of interval runs, and verify.py is the driver described below.

The half-length of the axis of a fan is called a throughout. The input intervals of fan rows are closed, with endpoints in millionths of a. Subdivision endpoints in the fan logs are in units of 2^-42. The proof may use only part of an input interval, as in Table 8.

## Requirements

- Level 1 of verify.py needs only Python 3 (version 3.9 or later) with its standard library, on a Unix-like system. It includes the exact checks of the periodic example.
- Levels 2 and 3 also need python-flint (Arb ball arithmetic) in the same Python, and a GNU C++ compiler with C++20 and the type __int128. verify.py checks both before it starts a replay and stops with a message if one is missing.
- The recorded runs used Python 3.14.4, python-flint 0.9.0 and GCC 15.2.0 on x86-64 Linux.
- Python must run with assertions enabled (do not use python3 -O). The programs are compiled with assertions on and with a trap on signed integer overflow.
- verify.py does not need Lean. The folder lean has its own requirements and commands (lean/README.md).

The C++ programs use integer and fixed-point arithmetic with directed rounding (Section 7). A floating-point square root serves only as a starting guess that is then corrected exactly, and floating point appears otherwise only in heuristic choices, printed diagnostics and timings. The Python scripts use Arb ball arithmetic or exact rational arithmetic. Each program for fans in stage2 and stage3 has 1032 to 1831 lines of C++, counting the files it includes.

## Commands

Run from this folder.

~~~sh
python3 verify.py --level 1
python3 verify.py --level 2 --work /some/empty/directory
python3 verify.py --level 3 --work /some/empty/directory --jobs 4 --status status.txt
~~~

Level 1 takes a few seconds. It checks every digest in SHA256SUMS, the digests in stage3/TABLES.txt, the two coefficient tables, and the primary fan logs. For each row it checks the header and PASS data against the row, sums wedges and links over the grids, checks the last zero and counts one more terminal zero than axis splits. It does not reconstruct these primary trees. It checks that the intervals cover [707106,950000] at degree four (with the band), [707106,897000] at degree six and [707000,972000] at degree five without gaps. It also checks the final lines of the other logs and every number in the coverage tables. Most of the accounting is done by the functions of stage3/replay.py. For stage4 it runs stage4/audit.py on the 89 logs and checks stage4/ledger.txt against the coverage tables and the logs of the main programs (see the section on stage4). For lean it checks, without Lean, that lean/AXIOMS.txt has one line for every theorem and lemma declared in the 26 Lean modules, in order, and names no axiom other than propext, Classical.choice and Quot.sound.

Level 2 takes a few minutes on four cores. It runs level 1, then replays the six scalar bounds, the two runs for Proposition 2.3, near4.py, domain.py, the upper ends, the small gap, the scripts for Section 5, the table audit, the startup checks, the optional controls, one short row each at degrees four, five and six, and the control described at the end of this file, which must not pass. In stage4 it compiles the nine sources, runs the eight unit tests with their deliberate corruptions, the penalty control and the recount of the first grids, and replays three short rows ([924000,926000] with search0.cpp and [915000,918000] with four.cpp at degree four, [810000,816500] with six1.cpp at degree six).

Level 3 runs level 1, then replays everything: the items of level 2, every row of every manifest, and every row of stage4/ledger.txt. The recorded CPU time of all items together is about 66,400 seconds (18.5 hours), of which about 26,000 seconds are the rows of stage4, so with four rows at a time this takes five hours or more. The short items that are not fan rows run first, then the fan rows, longest first, then the rows of stage4, longest first. The status file is rewritten after each item. Its columns are: time of completion, item, program, result (MATCH, MISMATCH with the first differing fields, or EXPECTED for the control), measured CPU seconds, CPU seconds printed in the new log, CPU seconds printed in the recorded log, and the maximum resident memory in MiB. The option --jobs-file names a file holding an integer which lowers the number of rows run at a time while the replay is in progress.

Replays never write into this folder. They run in a working copy (--work, default a new temporary directory) and the new logs are kept in WORK/new/ under the same relative paths. A replayed log matches when it equals the recorded log after the number following each word 'time' or 'sec' (in the logs of stage4, each word 'CPU' or 'sec') has been replaced by '*'. The programs for the upper ends and for a small gap also print a progress line 'visits ...' whenever a CPU-time threshold has passed. These lines depend on the speed of the machine and are removed before the comparison, except the last 'visits' line of each search, which is printed unconditionally before its PASS line.

Single rows can also be replayed with the scripts of the original computation, which check the PASS line only:

~~~sh
cd stage3 && python3 replay.py --check-only
cd stage3 && python3 replay.py --degree 6 --left 890000
cd stage3 && python3 replay.py --band
cd stage3 && python3 replay.py --scalar
cd stage2 && python3 replay.py --repair 944000
sh stage1/four/run.sh
sh stage1/four/seven.sh
sh stage2/upper/run.sh
sh stage2/flat/run.sh
~~~

These scripts write their programs and logs inside this folder.

## Compilation

verify.py compiles every program with the flags of the recorded runs.

- Rows of stage3 and the scalar bounds: stage3/build, that is g++ -O3 -DNICE -std=c++20 -march=native -mprefer-vector-width=512 -Wall -Wextra -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error (the macro NICE is not used by the sources).
- Five-fan programs and the band: stage2/balanced/make.sh, stage2/focus/make.sh and stage2/even/make.sh, the same flags without -DNICE.
- Proposition 2.3: stage1/four/run.sh and seven.sh, g++ -std=c++20 -O3 -Wall -Wextra -ftrapv.
- The upper ends, the small gap, degree.cpp and the startup checks: the undefined-behaviour sanitizer with -fno-sanitize-recover=all, as written in stage2/upper/build.sh, stage2/flat/run.sh, stage3/r4/start.sh and (for degree.cpp) g++ -O2 -Wall -Wextra -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all.
- stage4: stage4/build.sh, that is g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 -DNICE -DSHIFTED=s -DDEG=k -fsanitize=signed-integer-overflow -fsanitize-undefined-trap-on-error with the headers of the fan program of the row, and -DIMPROVE or -DIMPROVE -DSCREEN as described in the section on stage4 (search0.cpp without -mprefer-vector-width=512). The unit tests (stage4/test.sh) use -O2 -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=undefined.

No compilation in the replays produced a warning.

## What each computation proves

Each statement below is what the program checks, with the place in the paper where it is used.

**Proposition 2.3, inequalities for one tetrahedron (Section 6).**

- Proposition 2.3(i): stage1/four/body.cpp with fixed.h, jet.h, bounds.h and the weights stage1/prices.h, built by stage1/four/run.sh. Closed interval subdivision of the box [.06,1] x [0,1/4] x [0,1/2] x [0,3/8] x [0,1/2] x [-1/2,1/2] of shape coordinates (A, delta, w, p, q, r), with the necessary restrictions. The flat part A < .06 is Lemma 6.1 (no computation), and boxes in the neighbourhood of D_0 are passed to Lemma 6.2. Recorded: 966,407 nodes, depth 97, leaves 795, 722 and 481,687, 74.53 CPU seconds (stage1/four/body.log).
- Lemma 6.2: stage1/near4.py, an Arb check on the box of half-width .0001 around D_0 in the same coordinates. The cheapest labels are fixed there, and the half Hessian of the lower bound is strictly diagonally dominant with smallest row gap greater than .0474 (stage1/near4.log).
- Proposition 2.3(ii): the same program built with -DCHECK_SEVEN by stage1/four/seven.sh, with the seven price and no limit on the number of edges priced at seven, on the box with A in [.012,1]. Boxes with all dihedral angles at least 2 pi/7 are passed to part (i). Recorded: 26,189 nodes, depth 35, leaves 10, 1,445 and 11,640, 2.29 CPU seconds (stage1/four/seven.log).

**Proposition 6.3, lower bounds for the surplus (Table 4).** Each program is built with stage3/build and prints one line NAME nodes N depth D sec S leaves x y z with 2(x+y+z) = N+1.

- 6.3(a): stage3/reserve/check.cpp with the rectangles of stage3/reserve/targets.inc, log stage3/reserve/high.log (206,677 nodes).
- 6.3(b): stage3/slack/m20.cpp, which includes check.cpp, log stage3/slack/m20.log (436,917 nodes).
- 6.3(c): stage3/tiny/m45.cpp, which includes check.cpp, log stage3/tiny/m45.log (2,291 nodes), with the elementary arithmetic of the case A <= .012 in stage3/tiny/sym.py (stage3/tiny/sym.log).
- 6.3(d): stage3/ramp/check.cpp with argument 200 (stage3/ramp/200.log, 159,347 nodes) and stage3/ramp/central.cpp with argument 300 (stage3/ramp/c300.log, 219,199 nodes).

**Section 5, the geometry of fans.**

- Lemma 5.2 and Corollary 5.3: stage2/checks/sharp.py, brackets of the roots .970382..., .917784..., .859078... and .830122... for degrees 5, 6, 7 and 8 (stage2/checks/sharp.log).
- Lemma 5.4: stage2/checks/even.py, the small-gap table for gaps .19, .10 and .02 (stage2/checks/even.log).
- Lemma 5.5: stage1/domain.py, the decimal constants for gaps .19 and .26 (stage1/domain.log), and stage2/checks/even.py.
- Lemma 5.6: case 2 of stage2/checks/degree.cpp (with stage2/saturated/poly.h), a gap between link vertices with heights of the same sign exceeds .883 (25,465 boxes). Cases 3 and 4 of the same run, any two consecutive gaps sum to more than .950, and stage2/checks/twelve.py, an explicit fan of degree twelve, are not used by the paper. Both outputs form stage2/checks/degree.log.

**Proposition 4.4, degree five (Section 8, Table 7).** coverage/five.txt lists 33 rows covering [707000,972000], 32 with the program stage2/balanced/cert.cpp and one ([801000,805000]) with stage2/focus/cert.cpp. Both include stage2/cut/loss.h and its headers. Each row reads the table stage2/repair/opp2.dat and checks the target (7.1) for every marking that contains the axis, on its interval, starting from the initial angular denominator N and height denominator H0 of the row. The rows are listed in stage2/repair/manifest. Totals: 151,940,222 cells, 335,310,771 pairs, 10,496.02 CPU seconds.

**Proposition 4.5, degree four (Section 9, Table 8).** coverage/four.txt lists the rows. The proof uses:

- for a below .922: the 40 rows of stage3/manifest4 that start below .922 (programs stage3/offset and stage3/even), of which the row [920000,926000] is used only below .922, and the band [912860,912880] (program stage2/even/cert.cpp, table stage1/equal/safe6.dat, log stage2/even/logs/912860-912880.log)
- for a in [.922,.950): the 6 rows of stage3/manifestG (program stage3/shelf)
- for a in [.950,1]: inequality (9.3), proved by the first three searches of stage2/upper/check.cpp, run by stage2/upper/run.sh in modes 1, 3 and 4 (comparison slopes -32/100, 14/100 and 22/100) on [950000,1000000], table stage1/equal/safe6.dat (stage2/upper/run.log)

The 47 interval rows have 111,829,093 cells. The four rows of manifest4 that start at .926 or later are part of the recorded manifest but are not used. On the part of each of the 47 rows used above, the run checks (7.1) for every marking without the axis and with at least one marked member. Q is the shift of the program offset (the column q of the manifest).

**Proposition 4.6, degree six (Section 10, Table 9).**

- Every gap at least .001 and a in [.707106,.897]: the 42 rows of stage3/manifest6 (coverage/six.txt). The fifteen programs half, join, dual, focus, hybrid, twin, extend, ridge, cheap, slice, pack, crisp, keen, pace and roomy (Table 5) each sit in a folder of stage3 and share stage3/reserve/targets.inc, stage3/r4/curvature.inc, stage3/r4/ramp.inc, stage2/cut/poly.h and stage1/prices.h. Two focus rows use focus/show.cpp, which defines TRACE and includes the same cert.cpp. Totals: 296,479,834 cells, 649,469,737 pairs, 26,363.20 CPU seconds.
- A gap at most .001: inequality (10.4), by stage2/flat/run.sh (stability.py, anchors.py with stage1/patches.py, near.py, proof.cpp for (10.6) with the constants of slopes.h, and finish.py for the 2048 choices), table stage1/equal/safe6.dat (stage2/flat/run.log). Its first step, stability.py, evaluates both coefficient tables.
- a at least .897: the fourth search of stage2/upper/check.cpp (degree 6, comparison slope 189/100) on [897000,918000], table stage1/equal/safe6.dat, together with the cutoff .917785 of Corollary 5.3.

**Second differences of the weights (Section 10, (E2) to (E4)).** stage3/r4/curvature.inc holds startup assertions on the signs of the second differences used by the extended pieces. It is compiled into slice, pack, crisp, keen, pace and roomy and executed at the start of every run of these programs. stage3/r4/start.sh executes it once without a fan run (the recorded stage3/r4/start.log also lists three programs that are not part of this folder, and the replay compares its first six lines). stage3/r4/supports.py audits the weights and compares every extended piece with the table at all knots of its interval, and checks the source text of every price header in this folder (log stage3/r4/supports.package.log, produced from this folder).

## Dictionary between the paper and the programs

The following was read off the sources of the fan programs (stage2/cut and the programs that include it, stage2/even and the folders of stage3).

**Files of a fan program.**

- cert.cpp: the driver. It takes the arguments u v N H0 (and Q for offset), reads the table from standard input, prints the first lines of the log, runs the grids, the refinements and the splits of the interval of a, and prints the PASS line.
- prices.h: the weights (from stage1/prices.h), the table of coefficients (array coef), the marks (struct Mark), the features and their scalar product with a row of the table (Wedge::features and Wedge::dot), the enclosures of weights and clipped angles (charge, clip), the reference prices of an edge (choices), and the corner costs of a cell (unmarked and lower), including the operation (7.3), which is the function linearize.
- shape.h: the geometry of one member, namely the radius and the two spoke lengths of a link vertex from its half-width and height (struct Spoke), and the six squared lengths, the six dihedral angles and the score Y of a member (function wedge).
- links.h: the grid. Link vertex indices (Pos), cells (Cell), the initial enumeration and the rejections of cells (Mesh::first and Mesh::step), and the compressed storage of the 64 corner costs of a cell and a label (Packed), which can only lower a cost.
- loss.h: the graph of rounded states (struct Graph), with its nodes and arcs including the half states, the deletion test (filter) and one pass (prune).
- path.inc: the return bounds of one pass. branch.inc (six-fan programs from hybrid on): the recursive last pass. improve.inc (six-fan programs from dual on): the multipliers of the constraints .75 - T_j <= 0.
- trace.inc: the same return bounds as the grouped pass of path.inc, computed by the same code, which in addition prints a cheapest chain it finds (lines beginning 'at k'). slice, pack, crisp, keen, pace and roomy use it for the passes with G = 1 and N >= 126, and focus uses it in place of path.inc when TRACE is defined (focus/show.cpp, two rows). In stage2/cut it only prints a cheapest chain when a pass finds arcs below the goal.
- stage2/cut/poly.h: the arithmetic. Z is a multiple of 2^-42 in a 64-bit integer, W a 128-bit integer for products, I a closed interval, J a quadratic model (7.2) in six coordinates with a remainder bound, together with the verified square root, pi, the arctangent, the sine and the cosine.

**Edges of a member.** The vertices of a member are the ends A_- = (0,0,-a) and A_+ = (0,0,a) of the axis, numbered 0 and 1, and two consecutive link vertices v_i and v_{i+1}, numbered 2 and 3. The six edges are numbered 0 to 5 as 01, 23, 02, 13, 03, 12. So edge 0 is the axis, edge 1 the rim, edges 2 and 5 are the spokes at v_i (to A_- and to A_+), edges 4 and 3 are the spokes at v_{i+1} (to A_- and to A_+), and edges 2k and 2k+1 are opposite. The arrays T[6] (with T = 3 l^2/8) and t[6] (dihedral angles) of struct Wedge use this numbering, and t[0] is the gap.

**Marks and spoke states.** A set of marks is a mask of six bits, bit e for edge e. At degree five bit 0 is set, at degrees four and six it is not. The spoke state of a link vertex is (mark of its spoke to A_-) + 2 (mark of its spoke to A_+), a number from 0 to 3. A pair of spoke states is encoded as 4 x + y, where x is the state at v_i and y the state at v_{i+1}, that is, 4 (bit 2 + 2 bit 5) + bit 4 + 2 bit 3 of the mask (Mark::link). At degrees four and six the unmarked member is the extra state 16, so a cell has 17 possible states there and 16 at degree five. Call this code, including the special case 16, the label. A pair in the Cells and Pairs totals consists of a cell and a label. Masks with the same label can differ only in the mark of the rim, and the program keeps the least of their costs at each corner.

**The table of coefficients.** stage2/repair/opp2.dat has 42 lines of 15 integers. Lines 1 to 14 are the rows of p, lines 15 to 28 those of R_6, lines 29 to 42 those of R_4 (coef[0], coef[1], coef[2]). A value is 10^-8 times the scalar product of a row with the fifteen features in the order of (3.3): 1, X_0, X_1, U_0, U_1, 3Y, eta_1 Delta_1 chi, eta_2 Delta_2 chi, eta_3 Delta_3 chi, X_0^2, X_1^2, X_0 X_1, eta_1^2, eta_2^2, eta_3^2, with X = 8(T-1), U = 5t - 2 pi, index 0 for the root and 1 for the opposite edge. For a root e the adjacent edges are taken in the order ik, jk, il, jl (array adj), the opposite edge is e xor 1, and the row is 2 J_{alpha beta} + chi(opposite edge) with J the array type. The four-fan programs use R_4, the five-fan programs p, R_6 and R_4, and the six-fan programs R_6 and, from cheap on, R_4. The entry in which opp2.dat and safe6.dat differ is line 26, column 11: row 11 of R_6 (rows counted from 0), feature X_1^2.

**Cells, corners and half states.** A cell has six coordinates in this order: 0 the gap t_i, 1 the half-width h_i, 2 the height z_i, 3 the half-width h_{i+1}, 4 the height z_{i+1}, 5 the half-axis a. Coordinates 0, 1 and 3 are the angular ones. Angles are measured in units of pi/N and heights in units of z_*/H0. A cell is stored as the indices (h, z) of its two link vertices and an integer e, such that the index of its gap interval is h_i + h_{i+1} + 1 - e. The 64 corners are numbered by six bits, bit k set when coordinate k is at the upper end of its interval. Corners 0 to 31 lie at the lower end of the interval of a and corners 32 to 63 at the upper end, and each graph uses one end. At a corner the loss is E = e - 1 + (bit 1) + (bit 3) - (bit 0). For a cell with e = 0 or e = 1 there are twelve half states at each end: the half-width of v_i, or of v_{i+1}, or both, are at the midpoint of their interval, the loss is zero, and the cost is the mean of the costs at two opposite corners in the two coordinates at their midpoints, rounded down. For each cell and label, each end of the axis interval has a 64-bit mask of live states, bits 0 to 31 for its corners and bits 32 to 43 for its half states.

**Costs and the goal.** The cost unit is 2^-21 (unit = K/2^21 with K = 2^42 in prices.h). Corner costs are integers, obtained by rounding down. The goal theta of (7.1) is the constant goal of prices.h, which is 209 = floor(2^21/10^4) at degree five and 0 at degrees four and six. For a marked member at degree four or six the cost is B minus m/5, where m/5 = 1/50000. A bad walk is a closed walk of k arcs at one end of the axis interval, of total cost at most goal, with sum of I - E equal to 2N (2N - Q on a shifted grid, using the current Q). At degrees four and six it must contain a marked arc.

**Nodes and arcs.** A node is a doubled half-width index I = 2 eta, a height index and a spoke state. In a pass with group G the height index z is replaced by the integer nearest to z/G, rounded symmetrically about zero (G = 1 keeps every height). An arc carries the loss E, the cost and, at degrees four and six, one bit that says whether the member is marked.

**The lines of a log.**

- axis u v millionths n N h H0 goal theta: the row.
- The second line names the variant: activity at degrees four and six (preceded by shift Q eighths for offset), balanced or axis refinement at degree five.
- N n H h parents P links L children C time s: the start of a grid with angular denominator n and height denominator h. P cells come from the initial enumeration or the previous grid, with L live pairs of a cell and a label, and each cell has C candidate children (1, 4, 8 or 32: a factor 2 for each angular coordinate when the angular unit is halved and a factor 2 for each height when the height unit is halved).
- computed C links L time s: the number of cells whose corner costs were computed on this grid, and the number of their pairs. These are summed in the PASS line.
- group G axis X n M W w E b time s: a pass with heights merged in groups of G, at the lower (X = 0) or upper (X = 1) end of the interval of a, with M nodes, a range of w half-width indices and b values of the loss.
- pairs P arcs A directed D sweeps S time s: P pairs of nodes joined by arcs, A arcs, D entries of the lists of neighbours, and S the sum of the squares of their lengths, a measure of the work.
- groups G W w (six-fan programs): the number of groups of middle nodes of (R3) and the width of the tables of path costs. groups G leaves L depth D work K W w: the recursive last pass.
- best b marked m unmarked u byE n_0 n_1 ... (degrees four and six) or best b active n_0 n_1 ... (degree five): there are arcs whose cost plus return bound is at most goal, b is the least such sum multiplied by 2^-21, m and u count those arcs of marked and unmarked members, and n_E counts them by their loss E. no bad walk: there is no such arc.
- cells C links L byE n_0 n_1 ... sec s: after the pass, C cells and L pairs are live, and n_e counts the live cells by their value of e.
- axis split l m h depth d: the interval of a, with endpoints in units of 2^-42, is split at m.
- PASS axis u v visits V wedges C links L sec S: V cells were examined before the rejections, C cells had their costs computed (Cells in the paper) and L pairs (Pairs in the paper), in S CPU seconds. A run that reaches a limit prints INCOMPLETE in place of PASS, after a line memory cap ... if the limit was a storage limit.

The coverage tables use the names of the paper: grids is the number of 'computed' lines (the layers), cells is 'wedges' and pairs is 'links' of the PASS line, H0 is the initial H and Q the shift.

## The periodic example (folder example)

The remark of the paper on the degree condition of [A5] rests on two periodic examples, given as exact certificates. The format and the four claims are in example/FORMAT.txt. ex8_f5_d2 is the example printed in the paper, and ex8_f6 is a second example in which all six edges of the witness have degree five.

Three checkers, written independently of each other, test the four claims in exact integer and rational arithmetic. Each needs only the Python standard library and takes about a second.

- example/check1.py NAME: nondegeneracy and circumradius below 1 for every listed tetrahedron, strict empty circumspheres, with every lattice translate of every site that could come within distance 1 of the circumcentre enumerated from a proved box, the listed tetrahedra pairwise inequivalent with volumes adding up to the volume of a period and every triangle in exactly two of them, every squared distance greater than 2, and the degrees of all edge classes with the intermediate test.
- example/check2.py DIR NAME ...: the same claims by a separate program, with a lattice box bound for the candidate points of each circumball, the sum of the absolute determinants against six times the period volume, every site used as a vertex, every face class in exactly two tetrahedra and the Euler characteristic of the quotient. A sum of dihedral angles is printed as a floating-point diagnostic only.
- example/check3.py NAME: a third program, which enumerates all lattice images within distance 2 of each query centre by integer bounds on the lattice coefficients, reconstructs all sets of four sites of diameter at most 2 from the points alone and matches them with the listed tetrahedra, checks that every face occurs twice with the two opposite vertices on opposite sides, that every closed circumball contains exactly its four vertices, and encloses the covering radius and the density (with pi from Machin's formula).

By the strict empty-sphere tests and the volume count the listed tetrahedra and their translates form a face-to-face tiling, and it is the only Delaunay triangulation of the point set. The recorded outputs are example/check1.log, check2.log and check3.log, each for both examples.

Numbers to compare with the paper, for ex8_f5_d2 (coordinates in hundredths, all from the logs):

- 8 sites and 48 tetrahedra per period, period volume 17.979472, edge classes 14 of degree 4, 20 of degree 5 and 22 of degree 6.
- Least squared distance 20184/10000 = 2.0184, so the separation is 1.42070... (sites 0 and 6, the latter translated by -P1).
- Largest squared circumradius 247805874018531/249393580840000 = 0.99363373..., covering radius 0.99681178...
- Least power of a point that is not a vertex with respect to a circumsphere 198804461/1754757500 = 0.11329...
- Witness: row 20 (line 21 of ex8_f5_d2.tet), with vertices (0,0,0), (65,48,-120), (12,-86,-125), (-78,27,-120), which are x_0, x_4 - P3, x_5 - P2 - P3 and x_6 - P1 - P3. In the edge order 01, 02, 03, 12, 13, 23 its squared lengths times 10^4 are 20929, 23165, 21213, 20790, 20890, 20894, its values of T are 62787/80000, 13899/16000, 63639/80000, 6237/8000, 6267/8000, 31341/40000 (0.7848375, 0.8686875, 0.7954875, 0.779625, 0.783375, 0.783525), and its degrees are 5, 5, 5, 6, 5, 5.

For ex8_f6 (coordinates in units of 10^-4): least squared distance 200670074/10^8 = 2.00670074, largest squared circumradius 0.99664791..., witness row 21 (line 22) with all six degrees equal to 5 and values of T between 0.7665 and 0.8500.

Level 1 of verify.py runs the three checkers on both examples and compares their outputs with the recorded logs (in the floating-point diagnostic line of check2 the printed number is not compared). As a control it runs them on two mutated copies of ex8_f5_d2, one with the third coordinate of site 5 increased by 40 and one with DEN 101 in place of 100, and requires every checker to reject both. With DEN 101 check1 and check2 reject at the separation, and check3 rejects at its stored table of expected sizes (number of sites, DEN, number of rows, witness row and degrees). With the moved site all three reject at the geometric tests.

## The second implementation of the search (folder stage4)

The folder stage4 holds a second implementation of the search of Section 7 for degrees four and six, written independently of the fan programs of stage2 and stage3, and the logs of its runs on the 47 rows of Table 8 and the 42 rows of Table 9, with the same initial denominators N, H0 and Q. These runs are not part of the proof (Section 11 of the paper). They test the subdivision, the graph and the return bounds of the fan programs. They do not test the code for one cell, which both implementations use.

**What the two implementations share.** A source of stage4 is compiled against the headers of the fan program named in its row, that is stage3/PROGRAM, or stage2/even for the band [912860,912880], whose run reads stage1/equal/safe6.dat as the recorded band run did. It therefore uses the arithmetic of stage2/cut/poly.h, the weights of stage1/prices.h, the table of coefficients read from standard input, the marks (struct Mark), the startup checks, and the code for one cell in links.h, shape.h and prices.h with the files they include: the construction of a grid (struct Mesh) and its functions possible and step, that is the enclosures and the rejections of a cell, the geometry of a member, and the 64 corner costs of the function lower. The six-fan sources also use Wedge::improve (improve.inc) in the programs compiled with -DIMPROVE, which are the six-fan programs from dual on, and Wedge::allowed, the test of the marks that claim a degree-five edge, in the programs compiled with -DSCREEN, which are twin, extend, ridge, cheap, slice, pack, crisp, keen, pace and roomy.

**What is its own.** The second implementation has its own construction and subdivision of the domain of cells (which cells of the first grid are enumerated, with its own convention for the symmetries, and which children are formed at a refinement), enumeration of the corners and half states, storage of the costs, graph of rounded states with its reflections, grouping of heights and of starting nodes, accounting of the closure condition of a walk, and return bounds. It does not use Mesh::first, Packed, Sample, the table of symmetries, the enumeration of half states, loss.h, path.inc, branch.inc, trace.inc or the driver cert.cpp of the fan programs. The fan programs supply only the initial denominators and the shift Q of each row and, for comparison, the counts of their logs.

**Files.**

- search0.cpp: the first version, used for 39 rows (degree four on [707106,887000] and [918000,950000] including the six shelf rows, degree six on [868000,897000]). Its logs do not print the interval of a node.
- four.cpp: the version for degree four used for the other 12 rows, the 11 rows of manifest4 on [887000,918000] and the band.
- six1.cpp to six7.cpp: the versions for degree six. six1.cpp searches for a closed walk as two steps forward, the tested arc and three steps back. From six2.cpp on the walk is split into two paths of three steps from a common start to a common middle node, and the costs of a cell are stored in 16 bits per state relative to their least value with an integer stride, rounded so that a stored cost is never larger than the true one. six3.cpp changes the refinement schedule and can save its frontiers (below). six2.cpp and six3.cpp allow either parity of the starting node that occurs in a group, and from six4.cpp on the parity is charged to each path separately (or once for a group of one parity). From six5.cpp on the return bound of an arc is computed for both of its orientations. six6.cpp and six7.cpp keep the options in blocks that are released when the options are deleted, and six7.cpp differs from six6.cpp only in one refinement decision (7H < N in place of 6H < N).
- ledger.txt: one line per row, with the source and the program of the row, the counts of the main program, the counts of the log of stage4 and its CPU time. Its header explains the columns.
- logs/: the 89 recorded logs, named DEGREE.A.SOURCE.log.
- roots.cpp, roots.sh and roots.txt: a recount of the first grid of the 39 rows of search0.cpp. search0.cpp keeps some cells of the first grid that are images of other cells under the symmetries. roots.txt gives for each of these rows the counts of cells and options of the first grid as search0.cpp enumerates it and as the main programs enumerate it.
- test.cpp, test6.cpp and test.sh: the unit tests (below), with the recorded outputs in tests/.
- penalty.sh and control.log: the penalty control (below) and its recorded output.
- build.sh: the compilation of one source against the headers of one fan program.
- audit.py: the audit of the 89 logs against ledger.txt and roots.txt.

**Totals.** The 89 runs ended with PASS and no live option. They computed costs for 310,210,203 cells (87,964,197 at degree four and 222,246,006 at degree six) with 719,917,620 options, in 25,998.75 CPU seconds (4,337.40 and 21,661.35). On the first grid of every row the two implementations compute costs for the same numbers of cells and of options (pairs in the main programs) once the symmetry conventions are matched: 2,142,739 cells and 36,240,263 options in the 89 rows together, which are the numbers of the first line 'computed C links L' of the logs of the main programs. On later grids the numbers differ, because the two implementations prune and refine differently. An option of stage4 is a pair of a cell and a state, so its options correspond to the pairs of the main programs.

**The lines of a log of stage4.**

- degree k axis u v initial N H0 Q q penalty p: the row (p = 0 except in the penalty control).
- interval l r depth d n N h H wedges C opts O -> G:L ... CPU s: one node of the depth-first tree, a subinterval [l, r] of the half-axis a in units of 2^-42 with a grid of angular denominator N and height denominator H at depth d. C cells had their costs computed, with O options after the tests of one cell. Each pass of the return bounds prints its height group G and the number L of options still live after it. s is the CPU time so far. A node whose last pass leaves no live option is exhausted. Otherwise its children either halve its interval or refine its grid. The logs of search0.cpp omit the interval and the group.
- PASS axis u v scored C options O sec s: C and O are the sums over the nodes.

**Unit tests.** test.cpp includes one search version (test.sh VERSION, with test6.cpp for six6 and six7, which also tests the storage in blocks across block boundaries) and compares its graph and return bounds with an independent reconstruction of the ordered graph and an exact minimum computed by a 64-bit dynamic programme over the charge, on 14 instances at both ends of the interval of a and three groupings of heights, including exact ties, mixed activity, sparse masks, negative prices and missing returns. Where the reference can use an edge at a cost at most zero, the return bound of the version must be at most the exact minimum (for four.cpp equal to it), and every corner that is individually necessary must be kept. Each version passes 18,697 comparisons, keeping 31,003 necessary corners including 4,253 half corners at degree six and 28,861 including 3,802 at degree four. Each test is then run with two deliberate corruptions, which must be rejected: poison 1 overstates a necessary return (exit status 4) and poison 2 deletes a required half corner (exit status 5). The recorded outputs are tests/four.log and tests/six1.log to tests/six7.log. In them the versions are called v1 (four.cpp) and s1 to s7 (six1.cpp to six7.cpp), and their first two lines are the digests of the test program and of the search source as run. The sources in this folder differ from those only in their first two comment lines, so those digests are not the digests in SHA256SUMS.

**Penalty control.** penalty.sh runs four.cpp with the headers of shelf on [932000,936000] (N 56, H0 10). At the true prices the first pass at the root removes all 710,719 options of the 41,807 cells, and the run passes at the root. With 2,097,152 units (that is 1, in the unit 2^-21 of the costs) subtracted from every corner cost of every state other than the unmarked state 16, all 710,719 options stay live through the four passes at the root, the run prints 'unresolved at root (penalty control)' and FAIL, and exits with status 1. The recorded output is control.log. This shows that the outcome depends on the costs. It does not show that the search detects every error.

**The audit.** stage4/audit.py, which verify.py runs at level 1, checks for every row of ledger.txt:

- the digest of its log against SHA256SUMS, the first line of the log, and the PASS line, whose counts must be the sums over the nodes and equal the columns cells and options, with the CPU time and the number of nodes of the ledger,
- that the nodes form a complete depth-first tree in which every leaf is exhausted. For the logs with intervals the root interval is [u, v] rounded outwards to units of 2^-42, the children of a node halve its interval at the midpoint with the same denominators or keep it and double N, H or both, and no child has more options than the live options of its parent times the number of children of a cell. For the logs of search0.cpp the tree is rebuilt from the refinement and splitting rules of search0.cpp and must use every node exactly once,
- that each node has at most 17 options per cell and that its live options never increase from one pass to the next,
- that the root counts equal root_cells and root_options, and that the matched counts equal the root counts (for search0.cpp the counts of roots.txt) and the counts main_root_cells and main_root_options of the main programs.

It also checks that the rows cover [707106,950000] at degree four and [707106,897000] at degree six without gaps or overlaps (the row [920000,926000] is used only up to .922, as in the proof). verify.py checks in addition that the 89 intervals are exactly the rows used by the proof in coverage/four.txt and coverage/six.txt, with the same program, N, H0 and Q, and that the columns main_* equal the first 'computed' line and the PASS line of the logs of the main programs.

**Commands,** from this folder (WORK is an absolute path of an existing directory). The third and fourth lines replay the row [915000,918000] with the memory limit of the recorded runs, and its log can then be compared with stage4/logs/4.915000.four.log apart from the numbers after CPU and sec.

~~~sh
python3 stage4/audit.py
sh stage4/build.sh even four.cpp WORK/even.four
ulimit -v 5800000
WORK/even.four 915000 918000 64 10 0 0 < stage2/repair/opp2.dat > WORK/4.915000.four.log 2>&1
sh stage4/test.sh six7 WORK
sh stage4/penalty.sh WORK
sh stage4/roots.sh WORK > WORK/roots.txt
~~~

A program of stage4 takes the arguments u v N H0 Q p and reads the table on standard input (stage1/equal/safe6.dat for the band, stage2/repair/opp2.dat otherwise). The recorded runs used an address-space limit of 5,800,000 KiB (2,999,999 KiB for search0.cpp) and wrote standard output and standard error to the log. six3.cpp to six7.cpp save the frontier of every completed node in the directory named by the environment variable FAN_SAVE when it is set. The recorded runs did so, the saved frontiers are not part of this folder, and verify.py runs these programs without FAN_SAVE. Saving does not change the log.

## The Lean formalisation (folder lean)

The folder lean contains a formalisation in Lean 4 with Mathlib (Lean 4.36.0, Mathlib at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842) of the hand-proved steps between the certificates and the theorems: Lemmas 7.1 and 7.2, Proposition 7.3 in a model of cells, the argument for a sequence of passes on a fixed grid, the identity of Lemma 3.2, Lemma 4.7 from the numerical content of Propositions 4.4 to 4.6, and Theorems 1 and 2 as a proof conditional on stated earlier results and finite incidence data. It does not check the programs of stage1 to stage4 or their output. lean/README.md gives the versions, two build routes (a direct one with check.sh and one with Lake), the expected output (172 reports of #print axioms, each naming only propext, Classical.choice and Quot.sound, recorded in lean/AXIOMS.txt), the correspondence between the formal statements and the paper, and what is not formalised. verify.py does not run Lean. Its level 1 checks lean/AXIOMS.txt against the declarations of the Lean modules, and the digests of all files of lean through SHA256SUMS.

## The two coefficient tables

Every fan run reads a table of 630 integers (42 rows of 15) on standard input. All runs use stage2/repair/opp2.dat except three, which used the earlier table stage1/equal/safe6.dat: the band [912860,912880] at degree four, the program for the upper ends, and the computations for a small gap. The two tables differ in one entry only, entry 386 in reading order (line 26, column 11, counting from one), which is -2671318 in safe6.dat and -2911318 in opp2.dat. Both stage3/replay.py and verify.py assert this. That entry is not read by the four-fan test, and the change can only increase the corresponding six-fan term. stage3/TABLES.txt identifies the main table where applicable for the 140 logs it lists. The auxiliary stability.py in the small-gap run reads both tables.

## Recorded evidence and checksums

The recorded logs are byte-identical copies of the outputs of the original runs. They are the logs named in the coverage tables and in stage3/TABLES.txt, together with stage1/near4.log, stage1/domain.log, stage1/four/body.log, stage1/four/seven.log, the logs in stage2/checks, and in stage4 the 89 logs in stage4/logs, roots.txt, control.log and the logs in stage4/tests. lean/AXIOMS.txt and lean/check.log are the recorded outputs of the Lean replay.

- SHA256SUMS lists the SHA-256 digest of every other file in this folder, sorted by path.
- stage3/TABLES.txt lists, for 140 recorded logs, the SHA-256 digest of each log, the main coefficient table and the digest of that table (a dash where no table was read). Paths are relative to stage3.
- The coverage tables list, for each row, the interval, program, initial denominators, grids, cells, pairs, recorded CPU seconds, whether the row is used by the proof, and the log. Level 1 checks every number in them against the manifests and logs.
- The digests of the inputs that must not change (the first seven rows of Table 6): stage1/prices.h 233282c82684214b27db967224980fc40a640d06852ff2833eec1740a423ec02, stage2/repair/manifest 64ed4f805a8b80572910e2a96e8b999711a8afd2c15278c4adfd4e64f91712d6, opp2.dat a4da085fbf4aeb02d164c54a301bb2f1bafc5631415f92a3a8826484574130e7, safe6.dat 9c7cfab8fd143ffb88e0a954c0764111f92b51d0c8065492ec1dfb1064a82ee0, manifest4 270a11537d015357d7e4b086bf16fe6cabcacc971012f9fe73f384361a023b11, manifestG 30913f17e5856efae4f59822b304a0ea19ab9d6bac2600278a0747a0921fa909, manifest6 24c1d94bcfcc4e6081b40b11cd09d23beefecda401e4a3a13bc43ff2c5dbad49. The last row of Table 6 is the digest of the file SHA256SUMS itself.

## Expected output

Every fan log ends with a line PASS axis u v visits V wedges C links L sec S for its row, and the line before it reports zero live cells. The seven logs in stage3/r4/logs have one more line, exit=0, the exit status written by the script that ran them. A five-fan log starts with goal 209 and a four-fan or six-fan log with goal 0. The values are in the coverage tables. The runs for Proposition 2.3 end with BODY nodes 966407 depth 97 ... leaves 795 722 481687 and BODY nodes 26189 depth 35 ... leaves 10 1445 11640. The program for the upper ends prints PASS comparison minus P four times. The computations for a small gap end with PASS 2048 words with 1873 active throughout the middle, -sum P6 at least 600 millionths. A log of stage4 ends with a line PASS axis u v scored C options O sec S with the values of stage4/ledger.txt. A successful level 1 ends with the line level 1 PASS, and a successful replay ends with a line beginning level 2 replay PASS or level 3 replay PASS.

## Recorded CPU times

| Part | Rows | CPU seconds |
|---|---:|---:|
| Degree five (Table 7) | 33 | 10,496.02 |
| Degree four used by the proof (Table 8) | 47 | 3,085.90 |
| Degree four, rows of manifest4 not used | 4 | 23.90 |
| Degree six (Table 9) | 42 | 26,363.20 |
| Proposition 2.3, parts (i) and (ii) | 2 | 76.82 |
| Upper ends (final lines of the four searches) | 4 | 45.33 |
| Small gap (proof.cpp) | 1 | 19.49 |
| Proposition 6.3 (Table 4) | 5 | 48.68 |
| stage4, degree four (not part of the proof) | 47 | 4,337.40 |
| stage4, degree six (not part of the proof) | 42 | 21,661.35 |

The longest single row is roomy on [741000,745000] with 4,367.20 CPU seconds, and the longest of stage4 is the same interval with six6.cpp, 1,954.77 CPU seconds. The penalty control of stage4 took 154.66 CPU seconds. In a replay on a busy machine with simultaneous multithreading the measured CPU times can be about twice the recorded ones.

## Memory caps

The recorded runs used these address-space limits, and verify.py uses the same.

- Rows of stage3 (manifest4, manifestG, manifest6), the band and the scalar bounds: 3840 MiB per process (as set by stage3/replay.py).
- Five-fan rows: 2048 MiB per process (as set by stage2/replay.py).
- Compilations, the shell scripts of stage1 and stage2 and the small checks: 2048 MiB (ulimit -v 2097152 in the scripts).
- stage4: 5,800,000 KiB per process (ulimit -v 5800000 in its scripts) for the rows of four.cpp and six1.cpp to six7.cpp, the unit tests, the penalty control and the recount, and 2,999,999 KiB for the rows of search0.cpp.

## Controls

These are not part of the proof. The controls of stage4 (unit tests with deliberate corruptions, and the penalty control) are described in the section on stage4.

**A control that must not pass.** Levels 2 and 3 run the shortest five-fan row, [962000,972000] with N = 64 and H0 = 9, on a spoiled copy of the table in which the constant coefficient of every row of R_6 is lowered by 10^8 units, so that R_6 and C_6 drop by 1 at every root and the costs of members with unmarked edges drop with them. The run is limited to 120 CPU seconds. The control succeeds (result EXPECTED) when the log has no PASS line and at least one pass reports arcs whose cost plus return bound is at most the goal. On the true table the same row passes on its first grid with no bad walk in any pass. The control shows that the outcome of a run depends on the table it reads, and that a run in which states survive every pass does not print PASS. It does not show that the programs detect every error, nor that any recorded PASS is correct.

**Further checks that replay exactly.**

- stage3/audit/zero.cpp (log stage3/audit/zero.log): a repetition of the subdivision for Proposition 2.3(ii) on A >= .012, with a different bound for the prices and an interval for the multiplier (21,975 boxes). It is run with the scalar bounds.
- stage3/cuts/labels.py with stage3/cuts/cand3_rational.txt (log stage3/cuts/labels.log, and with --four stage3/cuts/labels4.log for stage3/cuts/cand4_rational.txt): two six-fans with rational coordinates on which the simpler payments of Section 11 fail and the payments of Section 3 pass, evaluated with Arb over all markings with unmarked axis. stage3/cuts/opp2.dat is a copy of stage2/repair/opp2.dat, and labels.py asserts that they are equal.
- stage3/r4/points/verify.py (log stage3/r4/points/verify.log): Arb checks of two four-fans with small positive sums. The first has its six vertex stars completed by 33 sites and 83 tetrahedra (stage3/r4/points/full.txt, full.tet and seed.txt), with normalized sum .0048493..., in three charts. The second is a family near a = .9523 with all gaps pi/2, together with the point a = .95.
- stage3/r4/points/words.py (log stage3/r4/points/words.log): Burnside counts of labelled six-fan words by the number of marked members. Its last three lines estimate the running time of a search that was not run.
