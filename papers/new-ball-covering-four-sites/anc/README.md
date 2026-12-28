# Verifying the four-site bound

Run the following command from this directory with Python 3.10 or later.

    python3 verify.py

The programs need only the standard library. No input files, network,
compiler or numerical libraries are required. All comparisons use
integers or exact fractions. Leave assertions on. The driver runs the
checks in sequence, checks the exit statuses and final lines, and
requires a specific failure in each of three negative controls. An
unexpected success, a different failure or a crash fails the run.
The complete standard output is in verification.txt.

## Expected output

A successful run has exit status zero. Its last nine lines are

    windows, subsets, passing initial tests
    65 112118825 740947
    graphs, certificates, stars, lift choices, feasible, unpruned, lists, tests, tight
    4329 30067 3167 902191 48649 2781 759648 606650 3
    Columns PASS
    Expected control-boost FAIL parity at 5 5 5
    Expected control-cost FAIL cost at interior maximum
    Expected control-target FAIL face determinant at 4152051 3168771
    Verification and three controls PASS

The three tight comparisons earlier in the output are

    tight 4152051 3168771 T 24 s 16 beta 40
    tight 7765607 1448033 T 24 s 16 beta 40
    tight 8355575 1448033 T 24 s 0 beta 20

The first two numbers are decimal masks for E and the doubled edges,
in the first window. Its six blocks all have the offsets (0,0),
(-1,0), (0,-1), (-1,-1) from low to high bits within the block.
The tight comparisons concern the determinant inequality at face
lists. They do not classify equality for the covering problem.

## What is checked

* arithmetic.py checks rational comparisons for the volume, gap,
  slice, prism and wall estimates, the final tangent plane in Section 4
  and the polynomial identity for (28). The monotonicity and geometric
  arguments are in the paper.
* parity.py gives all 30 rows of the table in Section 2. It enumerates
  feasible size triples and all distinct permutations of the extreme
  weights. XOR selects the nonzero parity sums in (5). Doubling the
  weights handles the half-unit addition. Each cube root is rounded
  down by binary search, with both adjacent cubes checked. The comparison
  with eight uses the sum before the final rounding to thousandths for
  display. The case 4 5 5 is handled by the triangle argument.
* columns.py proves the finite statement in Section 8. Every candidate
  either violates a necessary condition, is identified with a checked
  graph, has a length certificate, or passes (26) using (24). The
  enumerator asserts the reported counts. The geometry leading to the
  finite statement is proved in Sections 5 to 7.
* lengths.py supplies candidate integer weights. Every successful
  proposal is checked in columns.py using (27) and (26). The multiplier
  iteration can fail to find a certificate, in which case the branch
  stays in the search.

### Reading columns.py

Pairs are 01, 02, 03, 12, 13, 23. A projected edge is one bit. A set
of edges is the bitwise union. In a block the bit at position 2r+k
encodes the offset (29). The arrays pair and at give the masks for
a pair of colours and for the edges incident to a colour.

1. windows tries the six circular orders with 0 first and all 64 bit
   assignments per order. An arc is the set of starting vertices of
   its circular gaps. check visits all 65 surviving windows. For each
   colour triple a table stores the edges seen at least once and at
   least twice in consistent triangles. The union and intersections
   in twice count repetition within or across triples. A separate
   loop lists all consistent four-cliques. The remaining graph filters
   are Lemmas 3 and 4 and the exclusion of all six blocks of size two.
2. encodings applies permitted relabellings, the inverse of the basis
   matrix of two offset differences, then shifts all representatives.
   The code includes each block length and every transformed coordinate,
   with bias 80. Conversion to bytes checks the range. Only a match
   with an encoding of a previously checked graph skips a graph. start
   installs the original graph and clears all certificate decisions.
3. check_graph constructs the cliques again. wall_choices tries the
   forced walls and every required opposite pair from Lemma 4. link
   uses permutations to detect all possible vertex sets of a cycle,
   and allows the empty link when permitted. The four sets, called
   stars in the code, determine the walls by pairwise intersections.
4. lifts matches all choices in opposite pairs using (19). The mask
   ds is the set of doubled edges, n is T and repeat is s. It imposes
   (18), the parity in (20) and both upper bounds in (21), using
   num_components for four-cliques. feasible counts choices with enough
   total capacity. unpruned counts those still needing the face test.
5. face_vectors enumerates all bounded vectors with sum (20). terminal
   forms their product over the four missing colours, then constructs
   (22) and (23) afresh. Each surviving degree test gives an exact
   comparison using (24). The common denominator is the least common
   multiple of 1 through 28. Each division for a vertical term is
   checked for exactness. The horizontal coefficients are the N_e.
6. exclude applies the length proof at required walls, individual links,
   unions of successive links, and choices of doubled edges with enough
   face capacity. Its parameters seam and two give U and the current
   doubled mask. V consists of the bits in two outside seam. Before a
   completed lift choice two is zero. The certificate count excludes
   cache hits. Positive weights on height and a positive cost, nonnegative
   edge weights and the full quadratic maximum in (27) are checked.
7. inequality pins site 3, builds the symmetric matrix from the edge
   rows and computes its leading minors by fraction-free elimination.
   It checks every pivot is positive and every division exact. Length
   certificates need strictly positive margin in (26). At a complete
   face list zero margin suffices and a negative margin stops the run.

### Reproducing the multiplier choices

Each rule has coefficients (a,b,c) in a times squared horizontal
length plus b times squared height at most c. The tangents are reduced
by the common divisor. For m rules the initial multiplier is
floor(200000/(m c)). A round adds the rules with these multipliers.
For the proposals only, let J be the adjugate of the site block L,
d its determinant and B the cross block. Then d times the Schur
complement is K = d P - B^t J B with P the period block. The two
determinants used for the ratio give det(K)/d^2 = det(G)/det(L).

For an edge row (s,p) with site and period parts, put

    z = s^t J s
    q = d p - B^t J s
    t = q^t adj(K) q
    delta = det(K)
    scale = 2^32

The difference of the two rounded logarithmic derivatives is

    slope = floor(scale (t + z delta)/(d delta)) - floor(scale z/d).

The next multiplier for a rule is the nearest integer to

    200000 multiplier (a slope + b floor(scale/beta))/(3 c scale),

with halves rounded up. The height-only rule has a = 0. A singular
matrix, a nonpositive height weight, an unchanged update, a cost above
2^18, a multiplier outside 0 to 200000 or exhaustion of 80 rounds
can end the attempt without a certificate. The proof uses no
optimality or convergence property of this iteration.

## Running individual checks

Each of these commands should return status zero.

    python3 arithmetic.py
    python3 parity.py
    python3 columns.py

Each of these commands should return status one. In order, they remove
the extra weight for the parity bound, replace the cost by the larger
endpoint value at the first strict interior maximum, and lower 16384 to
16383 in the terminal test alone.

    python3 parity.py control-boost
    python3 columns.py control-cost
    python3 columns.py control-target

Their last lines must be

    FAIL parity at 5 5 5
    FAIL cost at interior maximum
    FAIL face determinant at 4152051 3168771

The first control gives 7981 instead of 8029 in the parity table.
The second cost passes both endpoints and fails at the vertex of the
quadratic. The third control fails at a genuine equality of the final
integer comparison.

## Runtimes

The complete driver took 183.29 elapsed seconds and 159.26 CPU seconds
with CPython 3.14.4 on an AMD Ryzen 7 9850X3D. Individual runs gave
the following elapsed times in seconds. The checks are single-process
and the driver runs them one at a time. No timing threshold is used.

| Command after python3 | Seconds |
| --- | ---: |
| arithmetic.py | 0.02 |
| parity.py | 0.05 |
| columns.py | 155.49 |
| parity.py control-boost | 0.02 |
| columns.py control-cost | 0.03 |
| columns.py control-target | 13.36 |

The standalone column run used about 23 MiB of peak resident memory
and gave the same output as the column part of verification.txt.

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

    86bbe97ecd19a359e26ee6752a7369615047806a813eb8288e5feebd30414f66
