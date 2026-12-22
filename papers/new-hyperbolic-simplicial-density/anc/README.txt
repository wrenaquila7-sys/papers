Ancillary files for "The simplicial density of hyperbolic ball packings increases with the radius"

replay.py
    Exact rational arithmetic for Proposition 12 (dimensions 4 to 63) and Section 7 (dimensions from 64 on),
    using only the Python 3.8+ standard library. It reads from main.tex the table of Proposition 12, the remark
    after it, the constants of Lemmas 13 and 14 and of Proposition 15 with the remarks after Lemma 13, the constant
    in (1) and the bounds that Section 8 quotes from the note in second/. It stops with an error if one of them
    disagrees with the computation or with the note, or if main.tex, second/second_verification.tex,
    second/certificate_d4_60.json or other_implementation/packing_monotonicity.log differs from the distributed
    file. Statements that are not numerical comparisons, and the decimal approximations marked as numerical in
    Sections 8 and 9, are covered by the digest only.
        python3 anc/replay.py                 (from the extracted source directory, about ten seconds)

other_implementation/packing_monotonicity.py, packing_monotonicity.log
    A second program for the inequalities of Proposition 12 and Lemmas 13 and 14. It computes
    the moments of 1 - Y_d and recovers the coefficients b_i by binomial inversion. For every 4 <= d <= 63 the six
    digits it prints for the smallest difference are those computed by replay.py, which compares them.
        python3 packing_monotonicity.py       (inside other_implementation/, a few seconds, prints the .log)

second/
    The second argument described in Section 8.
    second_verification.pdf (.tex)   the note with statements and proofs
    verify_certificate.py            checks every step of every grid for 4 <= d <= 60 and the table of the note
    certificate_d4_60.json           the grids
    mcert.py, cert.py                integer interval arithmetic, moments, the bounds
    run_all.py                       regenerates the grids and the data for the table
    partB.py, partB_constants.json   the exact arithmetic for d >= 61 (Section 4 of the note)
    test_basic.py                    controls for the interval code, with floats for comparison
    Run inside second/:
        python3 verify_certificate.py
        python3 partB.py
        python3 test_basic.py
        python3 run_all.py 4 60
    These take under two minutes in total. run_all.py and partB.py rewrite their output files in the current
    directory. verify_certificate.py stops if the grid file or the note differs from the distributed file.

replay.py reports failures by raising an error. The other programs use assert statements and refuse to start
under python -O. Every program with a command above also runs in isolated mode (python3 -I) and stops with a usage
line if it is given arguments it does not take. mcert.py is a library without a command line.
