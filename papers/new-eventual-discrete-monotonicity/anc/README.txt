Exact arithmetic for the two rank-three cutoffs

Run in this directory with Python 3. Only the standard library is used.

    python3 -B check.py

A successful run exits with status 0. It checks the width estimates, the
planar step, the preliminary bounds on the uncovered volume, the rational
tests for W and the final sums in Sections 5 and 6. It also checks the
constants at the end of Section 7. The table is transcribed in ROWS.
Decimal inputs are rational numbers. All comparisons precede formatting.

At 5000 the sum before rounding the individual terms is below 0.935999404.
At 2500 all eight rows pass, with the largest sum below 0.994747062.
The last row uses only the periodic estimate.

The default run requires both negative controls to be rejected. Reducing
the ten steps to three gives an upper bound above 1. At 2499 all eight
unchanged tests on G(W) fail. These controls test the stated calculation
and make no claim about failure of the mathematical inequality.

To run the three-step calculation as a proposed certificate, use

    python3 -B check.py --control

This command must print FAIL and exit with status 1.
