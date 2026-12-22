The Payne-Polya-Weinberger inequality under an upper curvature bound,
on spheres and on minimal submanifolds
Wren Aquila, December 2026

Reproduction
------------

Extract source.zip into an empty directory. In that directory, use a
Python environment with the three packages in anc/requirements.txt.
For example, on a Unix system with Python 3.14, run

    python3 -m venv env
    env/bin/python -m pip install -r anc/requirements.txt
    env/bin/python -IBu anc/replay.py

A successful run ends with "PASS complete". It takes about two
minutes on one core. No downloads take place during the computation.
The five programs run in sequence. Optimised Python with assertions
disabled is rejected. For the document run pdflatex on main.tex three
times.

The replay begins by comparing SHA-256 digests of main.tex, the
programs, this file and the dependency list with the values stored in
anc/replay.py. Any change to these files, even to whitespace in
main.tex, therefore stops the replay. The digests identify the exact
source edition. The mathematical checks are separate. After an
intended change run

    env/bin/python -IBu anc/digests.py --write

which rewrites the table in anc/replay.py.

Programs
--------

The programs reproduce the numerical illustrations mentioned in the
remark labelled rem:numerics of main.tex. They are illustrations. No
proof in the paper depends on them.

    model.py     Radial problems of Section 3. Space forms of
                 curvature 0, -1 and +1 (n = 2, 3, 5, three radii
                 each, R <= pi/2 on the sphere) and the rank one data
                 of the complex, quaternionic and Cayley hyperbolic
                 spaces, (n, d) = (4, 2), (6, 2), (8, 4) and (16, 8).
                 For each case: the problems (radial) and (degone)
                 solved in two independent ways, the equations
                 (radial), (degone), (geq) and (modelid) at many
                 interior points, the conclusions (a), (b), (c) and
                 (e) of the lemma labelled lem:model, m' = -ell
                 (mprime), the Bessel zeros in the Euclidean case, and
                 the ordering used in the lemmas labelled lem:second
                 and lem:ranksecond: the second radial eigenvalue and
                 the lowest eigenvalue of degree two exceed lambda'.
                 Also the elementary inequality behind (spheregap) on
                 a grid of radii, degrees, fibre eigenvalues and
                 dimensions.
    bessel.py    The lemma labelled lem:bessel for n = 2, ..., 60 and
                 n = 80, 100, 150, 200 on a grid of (0, 1) that reaches
                 within 10^-8 of both ends, its two Riccati equations,
                 formula (Eformula) against the definition of E, and
                 K_2 < 4 (remark rem:cyl).
    caps.py      First eigenvalue and lowest degree-one eigenvalue of
                 geodesic caps of S^n as functions of the radius, with
                 controls (hemisphere; closed forms for n = 3), the
                 identity (frame) for the regular simplex, and the
                 crossover values 0.57, 0.80 and 1.02 quoted in the
                 remark labelled rem:threshold.
    holes.py     The sets Omega_eps of Section 6 on S^2: the sphere
                 minus four closed discs of radius eps centred at the
                 vertices of a regular tetrahedron, and the cap C with
                 the same first eigenvalue. The sign of
                 lambda_2(Omega_eps) - lambda_2(C) at nine radii from
                 eps = 0.2 to 10^-8, the crossover between 0.0099 and
                 0.0098 with the first eigenvalue there (remark
                 rem:threshold), and controls: truncation, boundary
                 values, symmetry type, and a single hole against
                 finite differences.
    latitude.py  The radius R_n and the number mu_n of the
                 proposition labelled prop:lat for n = 2, 3, 4, 10 and
                 100: lambda(R) and lambda'(R), the first and second
                 eigenvalues of a geodesic cap of radius R in S^n,
                 R_n the zero of lambda(pi - R) - lambda'(R) in
                 (pi/2, pi) and mu_n = lambda(R_n), each computed in
                 two independent ways; the sign of the difference on
                 both sides of R_n and its monotonicity on a grid of
                 [pi/2, 3pi/4]; controls (hemisphere; closed forms for
                 n = 3), and the radius 2pi/3 on S^3.
    replay.py    Checks the digests, then runs the five programs.
    digests.py   Recomputes the digest table (not part of the replay).

Each program prints PASS lines and stops with a message naming the
failed check otherwise. The programs can also be run one at a time,
for example

    env/bin/python -IBu anc/holes.py

Methods
-------

For the radial problems two channels are used throughout. The first
evaluates closed forms (Bessel functions, Gegenbauer and Jacobi
functions written as hypergeometric functions) in 30 to 40 digit
arithmetic with mpmath. Derivatives come from the differentiation
formulas of the hypergeometric functions, not from the differential
equations, so the residual checks test the closed forms. The second
channel is a second-order finite-difference discretisation in double
precision, built only from the radial data, with Richardson
extrapolation. It supplies the ordered lowest eigenvalues, which shows
that the roots found in the first channel are the first eigenvalues.

holes.py writes eigenfunctions of the sphere with four holes as finite
sums of the functions P_nu^{-m}(-cos theta) cos(m phi) about the four
centres, which solve the eigenvalue equation exactly, and finds the
eigenvalues as zeros of the determinant of the boundary conditions, in
20 digit arithmetic (more digits near the holes). The symmetry of the
tetrahedron reduces this to two small systems, one for lambda_1 and
one for lambda_2 = lambda_3 = lambda_4. That these zeros are the first
and second eigenvalues follows from lambda_5 >= 6, by domain
monotonicity, and the multiplicity three of the second. The comparison
cap is computed from its one-dimensional problems.

latitude.py computes lambda(R) and lambda'(R) as zeros of
hypergeometric functions in 30 digit arithmetic, as caps.py does, and
independently by Chebyshev collocation in the variable cos r in double
precision, built only from the differential equations, which gives the
ordered lowest eigenvalues. The two values of R_n and of mu_n agree to
better than 10^-11.
