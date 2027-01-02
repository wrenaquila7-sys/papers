# Replay guide

These programs accompany the paper "Balanced triangles and planar averaging in coverings by convex discs".
They concern Sections 3, 4 and 6. All tests use exact rational arithmetic.

The replay uses Bash and Python 3.9 or later with assertions enabled (no -O). Only the standard library is used.

    bash replay.sh            runs both groups
    bash replay.sh balance    Sections 4 and 6, finite sign tests and the long balanced list
    bash replay.sh witness    Section 6.2, the short explicit balanced list

The script stops at the first failed assertion and prints "Completed" after each group. On an ordinary desktop
computer the whole run takes about one minute and uses less than 200 MB of memory.

## balance

`geometry.py` carries out the sign tests in the proof of Theorem 6.1. A polynomial in d, which stands for the
parameter delta of the paper, is tested on the whole interval 0 < d <= 10^-32 by comparing its lowest nonzero
coefficient with the sum of the others. The program checks

* that the 18, 24 and 30 listed points are the vertices of their convex hulls,
* the bounds for the areas of all triangles spanned by these points, in both orientations,
* the candidate values of 2M/3 for the 18-gon and the 30-gon, and the fit of the two candidates in both signs,
* the fit of the triangles used in the balanced list of Section 3, for the original 18-gon and for the one with the
  modified heights of Section 4.2 (printed as "dense").

Expected: counts [1578, 46, 8], [3920, 118, 10] and [7870, 226, 24] for the 18, 24 and 30 points, and the
coefficients 1, 0, -1/32, 1/32, 381/2048 and 1, 0, -7/256, 0, 600625/262144 of 2M/3. Two control lines report that
the triangle of node-zero points has smaller area than the optimal one, and that a triangle of the list does not
fit in the limiting hexagon.

`balance.py` builds the corrected list of Section 3.5 for N = 10^22. The corrections are stored as runs of constant
weight. The program checks that the three edge projections vanish exactly and that the mean of D over the list is
larger than 1 - 0.021 d^2 and larger than the two values of 2M/3 on the whole interval.

Expected: 82, 82 and 84 rectangles, 262260 runs for each correction, "pair residuals after inserting -R, all cross
projections zero", and the two lines "strict gap vs M". The control line on the variation shows that the list is not
balanced before the last corrections are inserted.

## witness

`triangles.json` contains 4822 triangles with rational vertices for the 18-gon (3.2) at delta = 10^-32, eta = 1/32.
`witness.py` tests the fit of every triangle against all 18 sides of the polygon, the exact balance of the directed
edge vectors, and the mean area. It does not use the other programs.

Expected: no triangle that does not fit, no unbalanced edge vector, and (mean D - 1)/delta^2 = -0.0200513... For the
exact value of 2M/3 in Theorem 6.1 this quotient is -1/32 + delta/32 + 381 delta^2/2048, approximately -0.03125. Two
controls follow. In the polygon with eta = 0 there are 2404 triangles which do not fit. After removal of one triangle
three directed edges have no partner.

`second_check.py` repeats these tests with other algorithms and shares no code with `witness.py`. It computes an
explicit shift for every triangle and inserts it in the inequalities of all 18 sides. It also checks the description of
the list in Section 6.2, that is the form (3.3), the numbers of triangles at the nodes, the distance of s from the nodes
and the statement on the heights r.

Expected: the same numbers, 601 triangles at each of 4 nodes and one at each of 7 further nodes for either sign, a
largest distance of 3829/16 times delta, and three controls. After removal of one triangle three edges have no partner.
If the first vertex of the first triangle is moved by (10^-50, 0), this triangle does not fit and four edges have no
partner. With eta = 0 there are again 2404 triangles which do not fit.
