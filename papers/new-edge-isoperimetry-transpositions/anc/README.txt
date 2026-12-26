Edge isoperimetry for permutations under all transpositions

Run the following command in this directory with Python 3 and the standard
library, with assertions enabled.

    python3 -I -B verify.py

The script checks the scalar inequalities in Sections 3 and 4. All endpoints
are rational. The logarithm enclosure is the 16-term formula in Section 3.
The script needs no input files and writes only to standard output.

There are 18 rows. The first four columns give k, v/k!, w/k! and 1000b.
The last two give lower bounds, in units of 1/10000, for J_v(b) and the
least of the three coefficients at the two endpoints combined. The script
checks the strict margins 7/1000 and 1/10 before rounding down for display.
The row for k = 6 ends in 73 and 1045.

The other checks cover the bipartite estimate at m = 3, 4, 5, log 2 < 9/10,
the threshold at k = 20 and the inequalities for c in Section 4.
A successful run ends with "All scalar inequalities passed." and exits 0.
