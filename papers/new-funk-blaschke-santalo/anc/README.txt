Ancillary files for "Entropic transport and the Blaschke-Santalo inequality in Funk
geometry" (W. Aquila, December 2026).

The three programs test finite identities and explicit numbers stated in the paper. They
use only Python's standard library, and every assertion uses exact rational arithmetic
(Python 3.9 or later, tested with Python 3.14). The inequalities of the paper are proved
analytically, and the only statements that rest on these programs are the two enclosures
in the remark on the means in Section 4, which pentagon.py certifies.

Run from this directory:

    bash verify.sh

verify.sh runs the programs with python3 -I, at low priority and with a memory limit of
about 6 GB (far more than is used). It writes the output of each program to <name>.log
as well as to the terminal. Every check is an assertion, and the whole run takes less
than a second.

check_examples.py   Sections 8 and 9 (the examples behind Theorem 4).
    The polynomial expression for D_m(r), the value D_m(1) = 4m^2 - 1 and the numbers
    b_m for n = 1, 2, for m up to 120. For n = 2 and r = 199/200: A > 26/25, the bound
    334/315 < (26/25)^2, and S_2(r) > 1 already for the first four terms. The planar
    polynomial h of degree nine is expanded in monomials, the constraint (36) is checked,
    and the second derivative of the ratio is computed from Gaussian moments by Wick's
    recursion, without orthogonal polynomials. It agrees with the spectral expression of
    Section 9. For the cubic direction of Section 8, formula (39) is checked for
    dimensions 1 to 90 at r = 1/2, 3/4, 24/25, 199/200, with the value 41182/214375 at
    n = 5, r = 24/25.

check_algebra.py    Sections 4 to 6.
    Line 1: the averages of the covariance, of the trace and of the product of the means
    under the splitting dP(1 +- t l) of Section 5, and the coefficient in (32).
    Line 2: the matrix equation SJS = 2aS + (b^2 - a^2)J with a skew block D, and the
    trace of Cov Y, from the equality analysis of Section 5.
    Line 3: the scalar optimization and the means of the shifted Gaussian pair in the
    proof of Theorem 14.
    Line 4: the coefficient form of identity (23), (2/pi) int_0^{pi/2} cos^m times
    2^m Gamma(1+m/2)^2 equals m!, and the expansion of both sides of (23) for the
    Euclidean ball against the right side of (1).
    Line 5: the coefficient form of identity (24).
    Line 6: the product step of the remark on sums of squared gauges in Section 4.

pentagon.py         The remark on the means in Section 4.
    For the pentagon with vertices (1,-2), (3,2), (0,3), (-3,2), (-1,-2), translated so
    that its centroid is the origin, and r = 1/2: rational enclosures of the second
    coordinates of J m_X / sqrt(pi/2) and J m_Y / sqrt(pi/2), which lie in
    (-0.310,-0.309) and (0.050,0.051).

Expected output:

    D polynomial, endpoint and b(m,1), b(m,2) identities checked for m=1,...,120.
    r, u, A, worst-case cost: 199/200 399/40000 33649193468476056001/32256000000000000000 334/315
    A^2 - worst-case cost = 29061411478931667982729432252088112001/1040449536000000000000000000000000000000
    Both centering integrals vanish. Direct Wick and spectral second derivatives agree.
    Planar second derivative of the ratio = 11677756296325865203843144084029370667/1380338388172800000000000000000000000000 ~ 0.008460067760474373
    Cubic dimension 5 rho 24/25 second derivative of ratio 41182/214375
    Cubic dimension 14 rho 3/4 second derivative of ratio 16/49
    Cubic dimension 63 rho 1/2 second derivative of ratio 65/36
    PASS
    PASS  Split means, covariance, trace penalty, supporting-plane coefficient.
    PASS  Gaussian block equation and sign of the skew-block correction.
    PASS  Scalar equality, normalization, shifted Gaussian means.
    PASS  All angular constants through m=131 and ball terms n=1..40, k=0..40.
    PASS  First-moment coefficients including the sqrt(pi/2) factor.
    PASS  Products of 1..6 copies and angular averaging in the lifted dimension.
    J m_X[vertical]/sqrt(pi/2) in (-0.310,-0.309), approx -0.309378535952
    J m_Y[vertical]/sqrt(pi/2) in (0.050,0.051), approx 0.050036181189
    Exact rational enclosures confirm negative dot product.
