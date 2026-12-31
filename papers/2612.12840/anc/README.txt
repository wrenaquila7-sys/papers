Ancillary files for "The isoperimetric problem for polyhedra with seven and with thirty-two faces"

The definitions in the paper govern the verification. For 32 faces the integers in "nodes", the decimal knot strings and the decimal
"kappa" in f32/cert32_C.json define the tables and the counting parameter (the key "HL" is the class written LH in the paper).
The decimal values given there for the optimal triangle value ("mstar") and its derivatives ("lam5", "lam6") are for display only: the
paper and all programs use the exact value and the exact derivatives of Section 5. Margins reported by the linear program
("margins_LP", "lp_margin_before_rounding", "delta_subtracted") are sample statistics from the construction of the tables. The interval
proofs use their own lower bounds. Indices are zero-based. Section 7.1 of the paper states how each table is evaluated.

DATA
  f32/cert32_C.json              thirty-two faces: knots, node integers (divide by 2^30), kappa
  f7/bip_cert.json               seven faces, pentagonal bipyramid: GE_numerators, GP_numerators (divide by 2^20), grid (i/10, j/10)
  f7/verify/exact_g1.json ...    seven faces, the four other triangulations in the order of the Proposition on seven faces, part (b):
  f7/verify/exact_g4.json        triangles, terms, tables (numerators / 2^20, grid (i/5, j/5)), lam_num and c_num (divide by 2^60)

FIRST PROGRAM (Python 3 with numpy; binary64 interval arithmetic with outward rounding; one thread)
 Seven faces, directory f7/verify/v3:
  python3 test_ia.py                                  tests of the interval library against high precision references (needs mpmath)
  python3 v2_local.py 40 1e-3 1e-3 1e-3               local argument at the sharp triangle T0' of the bipyramid inequality: writes
                                                      N_box.json after checking that the tables vanish on the box N and that the
                                                      interval Hessian is positive definite on 40^3 subboxes
  python3 v3_cap.py                                   the cap comparison b_7(74.7 deg) > 10 tan(pi/5)
  python3 bb.py bip ../../bip_cert.json OUT/bip 100000 1.4901161193847656e-08
                                                      the bipyramid inequality on all triangles of circumradius <= 74.7 deg, outside N
  python3 bb.py graph:T ../exact_gG.json OUT/gG_tT 100000 1.4901161193847656e-08      (G = 1..4, T = 0..9)
                                                      the inequality of triangle T of the G-th other triangulation, same domain
  (from f7/verify)  PYTHONPATH=v3 python3 v4_sums.py  the four totals of part (b) and the exact identity for the bipyramid (needs sympy)
  Each bb.py run writes OUT/<name>.npz (the final boxes with their lower bounds) and a log. Domain: (R, u, v) in
  [0, 21/16] x [0,1]^2, boxes with R beyond 74.7 deg are set aside. Expected time: about 2.3 hours for the 41 runs.
 Thirty-two faces, directory f32/verify/v3:
  python3 test_ia.py ; python3 test_zone.py           tests of the interval library
  python3 v2_local32.py 50 1e-4 1e-4 1e-4             local argument at T0 for the inequality k = 1: writes N_box32.json
  python3 w3w4.py                                     the window for kappa, the signs in the count, and b_32(45.1 deg) > V_32
  python3 bb32.py K OUT/bb_kK 50000                   (K = 0, 1, 2, 3) inequality K on all triangles of circumradius <= 45.1 deg
  Domain: (R, u, v) in [0, 51/64] x [0,1] x [0,1/2]. Knots are the binary64 numbers nearest to the decimals of the data file
  (Section 7.3 of the paper explains why this also proves the statement for the decimal knots). Expected time: about 70 minutes.

REPLAY OF THE FIRST PROGRAM'S BOXES (Python 3, standard library only, integer interval arithmetic; no code shared with the above)
  f7/verify/replay.py            exact tiling of a box file and re-proof of its boxes (about 10 ms per box)
  f32/verify/replay32.py, replay_w2.py, replay_w3w4.py, replay_full.py, full_status.py
  The replay reads the box files written by the first program and the files N_box.json / N_box32.json of the local arguments.

SECOND PROGRAM (Python 3 with python-flint; Arb ball arithmetic; its own coordinates, subdivision and local boxes): directory program2,
  see program2/README.txt.

THIRD PROGRAM (thirty-two faces only): see program3/.

HISTORICAL FIELDS IN THE DATA FILES
  The data files are byte for byte the files that the programs checked (hashes in MANIFEST.sha256), so nothing in them was edited
  afterwards. Some of their text fields were written when the tables were constructed, before any verification, and are historical
  construction metadata only:
   - f32/cert32_C.json: the field "what" (it calls the certificate "FLOAT-derived; NOT interval-verified" and states the inequality
     with the rounded decimals), the 40-digit decimals "lam5", "lam6", "mstar", and "kappa_window", "margins_LP";
   - f7/bip_cert.json: the fields "what", "inequality" (its words "see README" refer to a construction-time note that is not part of
     this package), "consequence", the floating-point values in "multipliers", and "lp_margin_before_rounding";
   - f7/verify/exact_g1.json ... exact_g4.json: "source" (the name of a construction-time file that is not part of this package),
     "delta_subtracted", and the convenience sums "sum_c", "sum_lam".
  The statements that were verified are Propositions "Four inequalities" and "Seven faces" of the paper, with the exact constants
  defined there. With the 40-digit decimal for "mstar" read literally, the inequality k = 1 would fail at the sharp triangle by about
  1.5e-42. No program uses these decimals.

WHICH RUNS THE PAPER REPORTS, AND THE REVISION PACKAGED HERE
  The box counts of the first program in Section 7.3 of the paper are those of its first complete runs (22 December 2026). The copies
  packaged here contain later revisions, made after a code review. They do not change the statements checked:
   - ia.py (both directories): reciprocal factorials with a single rounding and an exact check, sine and cosine series valid for every
     real argument (the argument is no longer clipped), assertions on the series bounds;
   - f7/verify/v3/tables.py: on a box that meets several cells, a table is enclosed by the hull of the bilinear pieces, not of all the
     nodes touched (16 of the 41 first seven-face runs used the earlier, wider enclosure);
   - v2_local.py, v2_local32.py: the checks at the sharp triangle are assertions, and the certificate hash is recorded (32 faces);
   - bb.py, bb32.py: the record of the local argument is checked before the box N is used, and input hashes are logged;
   - v3_cap.py: the constant 91/108 is enclosed exactly; certs32.py, consts32.py: the angle 2 pi/5 is enclosed as (2 pi)/5;
   - rmq2.py: a verbatim copy of the range-query class of f7/verify/v3/tables.py.
  BOXES_SHA256.txt lists re-runs with the packaged revision: for each box file the three counts, the SHA-256 of its box arrays and the
  SHA-256 of the file. Its header says which runs it covers. These re-runs give the same boxes as the first runs for most inequalities,
  and a few boxes fewer in some runs where the wider table enclosure had been used. After regenerating a box file, compare with
      python3 box_digest.py OUT/<name>.npz          (needs numpy)
  The file hash also covers the stored lower bounds and the certificate path given on the command line, so compare the box hash first.

MANIFEST.sha256 lists the SHA-256 of every file here.
