Ancillary files for "The Kleitman-West edge count at all ranks" (W. Aquila, December 2026).

The programs test selected finite identities and inequalities on small cases.
No proof depends on them. They cannot certify the asymptotic statements.

Use Python 3.10 or later (standard library only), Bash with ulimit -v, nice, tee
and date. Run the following in a writable copy of this directory.

    bash verify.sh

verify.sh runs the four programs below with python3 -I, at low priority and with a
memory limit of about 6 GB (far more than is used). It writes the output of each program
to <name>.log as well as to the terminal. Every check is an assertion, each program ends
with the line PASS, and the whole run takes a few seconds. All checks are in exact
integer or rational arithmetic, except the two lines marked FLOAT, which are
floating-point probes.

check.py            Sections 2 to 5 of the paper.
    Lemma 2 for binary entropy on rational step profiles, with its equality cases, as
    integer inequalities. The two-level reparametrisation in the proof of Lemma 2. The
    comparison in the proof of Lemma 4. On selected grids the symmetric bound
    in Lemma 3 is checked on all nonempty coordinate-symmetric events. On 59
    small Johnson products, exhaustive maxima at each nonzero size test the
    first bound of Lemma 3 for the lifts and Lemma 4, with a negative
    control. For 2 <= n <= 7 and 1 <= r <= n/2, all nonempty shifted families
    are tested for (6), the hole bound, the cross-group bound and (7) when
    w >= d0. Single shifts are tested on all nonempty families for slices with
    at most 15 vertices in that range. Conditional monotonicity is tested on
    the shifted families through n = 6. For 1 <= n <= 12 and 0 <= r <= n/2,
    all words are tested for (10), path counts and the segment bound behind
    (11). The prefix and block constructions of Sections 4.2 and 4.1 are
    tested at small sizes. The two FLOAT probes test (5), Lipschitz continuity
    and the construction of Section 4.1 at large sizes.

boundary_check.py   Section 7.
    The binary digit inequality and the Takagi formula for the cube. Tests of
    (15) with all matchings on selected slices, including initial and final segments,
    the distance law and the variance bound. Tests of (19) and the example
    after Theorem 8. For 2 <= n <= 7 and 1 <= r <= n/2, on all nonempty families
    of slices with at most 10 vertices and on sampled families of larger slices:
    the local chain rule and the bound R_k <= (sigma+log(k+1))/k at every
    nonempty fibre with at least one position remaining, the marginal bound and
    the averaged boundary identities of (16).

finite_check.py     Section 8. It imports check.py and boundary_check.py.
    For 2 <= n <= 10 and 1 <= r < n, checks (20) against exact optima when
    the slice has at most 20 vertices. For r >= 2 it also tests the link
    identities on selected families and the binomial squeeze for l.

rank_one_check.py   Section 8, the case r = 1 of the proof of Theorem 10. It imports
    boundary_check.py.
    On the complete graph, B = n/(n-1) mu(1-mu) >= H_1(mu), with equality only for
    the empty and the full family.

Expected output, without the time stamps:

    integer entropy inequalities + equality 2989 tight 285
    two-height endpoint moves 324
    mixed product comparison, rational powers through j=14
    induced Cartesian subfamilies 335453 graphs 59 negative control 48
    symmetric grid events including repeated labels 35184
    compressions 506149 shifted families 559 conditional slice fractions 23363 localization checks 23687
    hull geometry + dominated path counts 4732 nonzero area corrections 4684 strict ballot products 2242 ballot and binomial mode tests 230
    prefix group degrees against direct adjacency 751
    complete and complementary block edge counts 242
    FLOAT superadditivity and slopes 10000
    FLOAT attainable degrees on polynomial scales 104
    PASS
    Takagi formula 2056 and binary digit superadditivity 131328
    matching cubes 1107 families 2366 slices 16 strict inequalities 989
    lex fixed-coordinate decompositions 1981
    lex example 79
    exact residual KL and edge identities 1543 families 314149 fibres
    PASS
    finite H_r boundary cases surveyed via exact max DP 1120308
    link identities on families 5652 binomial squeezes 144
    PASS
    rank one cut, normalization and base inequality on families 8217 strict 8191
    PASS
