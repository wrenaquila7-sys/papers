program2: the second verification program for the computer-assisted statements
================================================================================

What it checks
--------------
- Proposition 10 (the four inequalities for thirty-two faces), types k = 0, 1, 2, 3, on circumradius R <= 45.1 deg and separately on
  R <= arccos(5/6); strict everywhere except k = 1 at T0, where a local box N with a positive definite Hessian is used.
- Proposition 15 (seven faces): the bipyramid inequality (a), strict except at T0' (local box N), and the 40 per-triangle inequalities of
  the four other triangulations (b), on R <= 74.7 deg.
- The admissibility of all tables (exact, on the integer node values), the list of the five triangulations of the sphere with seven
  vertices, the coupling structure of every edge, the bounds of Proposition 15(b), the identity 10 c0 + 2 pi (5 lamE + 2 lamP) =
  10 tan(pi/5), the two cap inequalities (b_7(74.7 deg) > 10 tan(pi/5), b_32(45.1 deg) > V32), the bound of the smaller concentric cap
  at arccos(5/6), the window pi lam6/3 < kappa < pi lam5/3, and the agreement of lam5, lam6 computed from their definition with the
  closed forms (numerical agreement to about 45 digits; this is not a symbolic proof).

Method
------
Ball arithmetic (arb, through python-flint), outward rounding throughout. A triangle with circumradius R is described by R and
y_k = psi_k / (2 pi), where psi_k is the arc of the circumscribed circle cut off by side k (side k is opposite corner k; the arc does
not contain corner k); y_0 + y_1 + y_2 = 1. The domain [0, Rtop] x {simplex of arcs}, degenerate triangles included, is covered by cells
R-interval x (square or lower half-square in (y_0, y_1)); all cell corners are exact dyadic numbers, and the leaf cells are checked to
tile the domain exactly. Rtop is a dyadic number just above the bound on R. On each cell the slack is bounded below by the larger of the
natural interval enclosure and a mean value form; the tables are piecewise bilinear, so the mean value form uses Clarke's generalized
gradient (Lebourg's mean value theorem), enclosed by the hull of the gradients of the table cells met. A cell is accepted only if the
lower bound is positive (or if it lies in the local box N). The angles are computed as alpha_k = h_k + d_{k+1} + d_{k+2},
d_j = atan(2 q sin h_j cos h_j / (1 - 2 q sin^2 h_j)), q = sin^2(R/2), h_j = pi y_j, which equals pi - phi_{k+1} - phi_{k+2} with
phi_j = atan2(cos R sin h_j, cos h_j) and has no branch cut.

Local argument (local_t0.py): at the point z0 of T0 (or T0') the slack and its gradient vanish exactly (by the definition of the
constants for T0; by the computation of lamP, lamE, c0 for T0'); the program prints both at 256 bits, checks that every table vanishes
identically on a dyadic box N containing z0, and that the interval Hessian of the slack is positive definite (principal minors of orders
1, 2, 3, Sylvester) on every sub-box of a cover of N. Then the slack is positive on N except at z0.

Requirements
------------
Python 3 (tested with 3.14.4), python-flint (tested with 0.9.0), numpy (tested with 2.5.2), mpmath (tested with 1.3.0; used only by
consts32.py's cross-check and by the self-tests). Each run uses one thread.

Data layout
-----------
The program reads, relative to its own folder:
  ../f7/bip_cert.json, ../f7/verify/exact_g1.json ... exact_g4.json, ../f32/cert32_C.json
Knots of cert32_C.json: read as the exact decimal fractions printed in the file (default). With the environment variable
F32_READING=binary64 they are read as their nearest double precision numbers, and kappa is then also replaced by its double. The
constants lam5, lam6, mstar are the exact first-order data at T0 (consts32.py), not the 40-digit decimals stored in the file. The
mixed class written LH in the paper is called HL in the file. The seven-face knots are the exact rationals i/inv_dtheta, j/inv_ds
(bipyramid: steps 1/10).

Entry points and commands (run from any directory; P = path of this folder)
---------------------------------------------------------------------------
1. Local boxes (seconds to a minute):
     python P/local_t0.py bip 8 4 N_bip.json      # T0': N of half-width 2^-8, 16^3 sub-boxes
     python P/local_t0.py f32 9 5 N_f32.json      # T0:  N of half-width 2^-9, 32^3 sub-boxes
   Expected in the output file: "tables_vanish_on_N": true, "pd_all": true; slack and gradient at z0 of order 1e-74.
2. One inequality by branch and bound:
     python P/run_one.py <which> <outprefix> [maxeval] [N.json]
   which = bip (Proposition 15(a); give N_bip.json), g<G>t<T> with G = 1..4 and T = 0..9 (Proposition 15(b): triangle T of
   exact_g<G>.json), f32k<K>_R0 or f32k<K>_451 with K = 0..3 (Proposition 10 on R <= arccos(5/6) or on R <= 45.1 deg; for K = 1 give
   N_f32.json). maxeval 0 means unlimited. Output: <outprefix>.json (summary), <outprefix>.npz (all leaf cells with their lower
   bounds), <outprefix>.log. The inequality is proved when the summary shows "fails": 0, no leaves with flag "0" or "-1", and
   "volume_ok": true (exact tiling check).
   Full verification:
     for g in 1 2 3 4; do for t in 0 1 2 3 4 5 6 7 8 9; do python P/run_one.py g${g}t${t} g${g}t${t} 0; done; done
     python P/run_one.py bip bip 0 N_bip.json
     for d in R0 451; do for k in 0 2 3; do python P/run_one.py f32k${k}_$d f32k${k}_$d 0; done
                         python P/run_one.py f32k1_$d f32k1_$d 0 N_f32.json; done
   (repeat the thirty-two-face runs with F32_READING=binary64 for the other reading of the knots).
3. python P/comb_v4_cap.py      # triangulations, couplings, bounds, cap numbers (seconds); prints JSON
4. python P/consts32.py         # lam5, lam6, mstar from the definition; closed forms; window (seconds); prints JSON
5. Self-tests (floating point tests of the rigorous code; no proof relies on them):
     python P/test_geom.py 1 300    # geometry against an independent 3D-vector computation (ref3d.py, 50 digits)
     python P/test_tables.py        # table enclosures against exact rational evaluation
     python P/ctl_z0cells.py        # cells containing z0 are refused at every depth when N is not used

Expected cell counts and times (one thread of a loaded desktop machine; the double precision reading of the knots gives identical counts)
-----------------------------------------------------------------------------------------------------------------------------------------
  bip                      249,348 cells (444 inside N)          about 2.5 min
  g1t0 ... g4t9 (40 runs)  99,857 to 642,897 cells each,         1 to 6 min each
                           9,616,843 in all (with bip: 9,866,191)
  f32k0_R0 / k1 / k2 / k3  623,328 / 624,456 (1,093 inside N) / 505,365 / 618,826 cells        5 to 7 min each
  f32k0_451 / k1 / k2 / k3 733,248 / 746,384 (1,116 inside N) / 641,059 / 773,390 cells        7 to 11 min each
All runs: 0 failures, exact tiling.
