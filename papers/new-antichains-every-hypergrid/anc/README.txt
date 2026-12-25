Ancillary files for "Exponential precision for the number of antichains in every hypergrid"
(W. Aquila, December 2026).

The two programs test finite identities and inequalities from the paper on small cases, in exact
integer and rational arithmetic. No proof depends on them. They cannot certify the asymptotic
statements or the constants of the paper.

Use Python 3.10 or later (standard library only). In a copy of this directory run

    python3 check.py
    python3 completion.py

Every test is an assertion, so do not use the -O flag. Each program ends with the line
"PASS, all arithmetic exact". check.py takes under a minute and completion.py about a second.
The random choices are seeded. The output below was reproduced with Python 3.14.4.

check.py        Sections 3, 4 and 6 of the paper.
    Section 6. On all 1099 labelled graphs with one to five vertices and on 40 random graphs with
    seven or nine vertices, each with a random fractional matching in multiples of 1/128, the tests
    check Lemma 12 with b = 1/10 at activities 1/2, 1, 2 and 50 for integer cutoffs from 0 to the
    order of the graph. For every independent set they check the plus case of (9) on the vector
    from (12), the identity (10), the bound in (11), and (12). They test the estimates leading
    to (13)-(16) with the actual squared error and per-step deletion counts. Closed walks for
    Lemma 13 in dimensions 1 to 30. The spectral tail in the proof of Lemma 14 for all independent
    sets of the cubes of dimension 3 and 4.
    Section 3. The flow of Lemma 5 for t = 2. Lemma 7 on pairs of consecutive layers of five small
    grids, for all disjoint pairs of sets B and A minus B: the bound for the weight of the
    restricted matching (996 cases) and the identity for the partition function (at four
    activities). The flows used there are built by the product rule (14) of arXiv:2612.40703v1
    with a fixed binary splitting of the coordinates, and are checked against the conditions (2)
    and (3). The decomposition in the proof of Lemma 8 on nine grids, for eight sets D each,
    compared with a direct enumeration of the antichains. The numbers of antichains of the nine
    grids are compared with binomial coefficients, Dedekind numbers and MacMahon's product.
    Section 4. The two-layer lower bound for A in Theorem 1 on the nine grids. Lemma 9 for every
    antichain of these grids and every m < t: the antichain lies in the region of its down-set,
    and the region has at most n m t^(n-1) elements and at most m elements on each diagonal. The
    count at the end of the proof of Lemma 9 (points of rank less than h/2 - gamma h, with the
    bound exp(-gamma^2 n/2) replaced by a rational number below it) and the inequality for the
    layer below the middle in the proof of Theorem 1 use exact layer sizes for t = 2, 3, 4, 5, 7,
    12, 31 and 2 <= n <= 40, and also n = 200, 250 for t <= 5. The tail test requires gamma n >= 1
    and the layer inequality is checked for n >= 3.
    Six deliberately faulty variants of these statements are evaluated as well, and the program
    checks that each of them fails in at least one case. The six lines before the last line of
    the output give the numbers of failures.

completion.py   Section 7 of the paper. It imports check.py.
    For d = 1, 2, 3, 4 the program checks by enumeration that G' with at least d w edges exists
    for random fractional matchings on five small grids. For 173 small examples of G' it constructs
    H, omitting unused cube factors that only repeat the graph. It checks all degrees, the vertex
    count, unit edge lengths and the neighbours of vertices of the second kind. It checks closed
    walk bounds through length 10 from sampled vertices and compares partition functions for
    completions of at most 19 vertices. It checks the short return sum and the bound for the
    remaining times in Lemma 15 for 8 <= d <= 192.

Expected output of check.py:

    grid (2, 2) largest layer 2 antichains 6
    grid (3, 2) largest layer 3 antichains 20
    grid (4, 2) largest layer 6 antichains 168
    grid (5, 2) largest layer 10 antichains 7581
    grid (2, 3) largest layer 3 antichains 20
    grid (2, 4) largest layer 4 antichains 70
    grid (2, 5) largest layer 5 antichains 252
    grid (3, 3) largest layer 7 antichains 980
    grid (3, 4) largest layer 12 antichains 232848
    pass Lemma 12 inequalities 27456
    pass Lemma 5 for t = 2, ranks 4030
    pass Lemma 7, identities 3984
    pass Lemma 7, weight bounds 996
    pass Lemma 8, antichain polynomials of sets D 72
    pass Lemma 9, antichains inside their regions 709537
    pass Lemma 9, tail counts 929
    pass closed walk bounds 270
    pass graphs with at most five vertices 1099
    pass identities (9) to (12) 16205
    pass layer inequality of Theorem 1 274
    pass lower bounds of Theorem 1 36
    pass nonempty seed sets 21679
    pass random graphs 40
    pass refinement steps (13) to (16) 32410
    pass spectral tails 778
    pass strictly positive spectral tails 32
    pass test flows, condition (2) 586
    pass test flows, condition (3) 586
    faulty variant detected (12) with a minus sign 1685
    faulty variant detected Lemma 12 with b = 1 6555
    faulty variant detected Lemma 7 without the weight lost to N(B) 692
    faulty variant detected Lemma 8 with incompatible halves kept 85014142
    faulty variant detected Lemma 9 with only the maximal boxes of J 432574
    faulty variant detected tail bound with exponent 4 gamma^2 n 101
    PASS, all arithmetic exact

Expected output of completion.py:

    pass closed walk bounds in completions 3830
    pass partition function comparisons 220
    pass regular completions 173
    pass return sums in Lemma 15 185
    pass truncations with at least d w edges 1200
    pass vertices of completions 42764
    PASS, all arithmetic exact
