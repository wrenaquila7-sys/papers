Exact checks for Sharp Renyi entropy bounds for sums of two independent
copies of a log-concave variable

Run from the directory containing main.tex with Python 3.10 or later.

    python3 -B anc/rational.py

Use the standard library with assertions enabled. Do not use -O or set
PYTHONOPTIMIZE. No other files, packages or network access are needed.
The name fuli.tex in the module docstring refers to main.tex. The
section numbers agree.

The calculation certifies the two finite estimates in Section 7, the
series bounds in Section 8 and the scalar inequalities of Sections 8-9.
It uses integer and rational bounds, including the quadrature error and
tail. The 2048 intervals in q = p-1 cover the entire range 0 < q <= 1.
The midpoint step is 1/128 and the diagonal uses 256 intervals in k.
Tile i denotes the closed q interval [(i-1)/2048, i/2048], intersected
with (0,1]. Only the displayed approximations use floating point.
Section 9 describes the bounds and their correspondence to the tests.

A successful run exits with status 0. Expected output follows.

Finite comparisons passed. Gain integral lower bound 0.024616365548615807
N,M,K 2048 128 256
ray4 min lower bound 0.002221213224991244 on tile 1 PASS
rays min lower bound 0.004629629629629629 on tile 2048 PASS
corner min lower bound 0.0006841190702100704 on tile 434 PASS
slope min lower bound 0.004402033805114445 on tile 1408 PASS
diagonal min lower bound 0.019709995861923325 on tile 2048 PASS
curvature min lower bound 0.04776646176560053 on tile 1409 PASS
first moment min lower bound 0.020504207649815556 on tile 2048 PASS
curved edge min lower bound 0.00015709251178035736 on tile 1409 PASS
PASS

Optional negative control

    python3 -B anc/rational.py 64 32 32

The deliberately coarse enclosures leave five signs unresolved. Expect
FAIL for ray4, corner, slope, diagonal and curved edge, exit status 1
and no final PASS. This tests the rejection of insufficient bounds.
