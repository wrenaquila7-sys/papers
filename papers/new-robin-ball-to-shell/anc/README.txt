Ancillary files for "The ball-to-shell transition for the Robin Laplacian with negative
boundary parameter in high dimension" (W. Aquila, December 2026).

The program check.py verifies the algebraic identities and the numerical margins used in
the paper and recomputes the floating-point values quoted in it. No proof depends on the
floating-point part, and it cannot certify any asymptotic statement.

Use Python 3.10 or later with SymPy and mpmath (tested with Python 3.14, SymPy 1.14 and
mpmath 1.3), and Bash with ulimit -v, nice and tee. Run the following in a writable copy of
this directory.

    bash verify.sh

verify.sh runs check.py at low priority, on one thread and with a memory limit of about
6 GB (far more than is used). It writes the output to check.log as well as to the terminal.
The program uses assertions and ends with the line PASS if they succeed. The run takes
about one minute.

check.py

  Part 1 (EXACT, SymPy and rational arithmetic). The identities behind the paper's
    displays: the flux identity (2.4), the radial density (5.8), the identity (7.1)
    between the density of the vector field and the cost of a spherical hole, the
    first-order expansions that give (7.3), (7.4) and the value d_n, the derivatives of
    the model f_beta, the second-order coefficient 1/3 - r^4 + 2r^6/3 and the limit 5/6
    of Remark 16, the two endpoint eliminations of Lemma 13 and (9.8), the
    logarithmic integral of Section 9.2, the cap inequality (4.6) and the heat-kernel
    integral of Lemma 8. The rational margins of the pointwise inequality (5.4), of the
    collar in Lemma 9 (coefficient above 1/20) and of Section 10 (1/10 - 2/2500 > 1/12,
    1/1000 - 2.3/2500 = 8/100000, and the others).

  Part 2 (FLOAT, double precision and mpmath).
    In the scan over 8 <= n <= 60000 the first successes are
    d_n < L_n at n = 14427, b_n <= L_n at n = 15008, L_n <= U_n at
    n = 39578. Each comparison changes sign once in the scan. This gives no effective
    dimension for Theorems 2 and 3.
    Three controls for the criterion (7.8) of Lemma 13, which decides whether a shell
    has a larger first eigenvalue than the ball. In the plane the criterion vanishes at
    the critical coupling and inner radius reported by Dai, Sun and Zhang
    (arXiv:2612.09325, Theorem 1.1), up to the sixteen digits given there. In dimension
    three, where the radial solutions are elementary, the tie of the shell of inner
    radius 0.15 found from the criterion agrees with the one found from hyperbolic
    functions. In dimension 128 the criterion evaluated as defined agrees to 60 digits
    with the simplified evaluation used for Table 1.
    Table 1 gives b_n, p_n, d_n, the scaled tie difference c_n, and the comparison
    with Remark 16 and with the expansion (1.4).
    The tie itself is computed internally. The table uses the leading outer coefficient
    and integrates up to z = 160. The column e is printed to three decimal places here
    and to two in the paper. The last column is an additional check.

Expected output:

    EXACT  Riccati identities: flux identity, D_0, D_- = J + (r/n) J', Newtonian term over J
    EXACT  first-order expansions, the model f_beta and its derivatives, the value d_n
    EXACT  second-order weight coefficient 1/3 - r^4 + 2 r^6/3 and the limit 5/6
    EXACT  endpoint eliminations, logarithmic integral, cap inequality, heat-kernel integral
    EXACT  margins of the pointwise field inequality and of the collar (coefficient above 1/20)
    EXACT  Section 10 constants, the angular payment identity, the convexity gap, layer comparison
    FLOAT  first n with d_n < L_n: 14427, with b_n <= L_n: 15008, with L_n <= U_n: 39578
    FLOAT  control n = 2: criterion at the planar critical pair of Dai-Sun-Zhang = 1.7e-16
    FLOAT  control n = 3, inner radius 0.15: tie at 3.95536051786 by the criterion and by elementary functions
    FLOAT  control n = 128: exact and simplified criterion differ by 3.99e-74
    FLOAT  Table 1. tie = coupling at which the shell of inner radius p_n ties with the ball,
           c = (tie - d_n) n^2 / b_n^3, K = (1-p^2)^2/2 + (1/3 - p^4 + 2p^6/3)/(1-p^2), e = (c - K) b_n,
           three = log n + (1/2) log log n + (1/2) log(2e), four = three + (2 log n)^(-1/2)
           n          b_n          p_n         d_n           c        K        e      d_n-three  d_n-four
      2^7      6.891143    0.241728      6.858482    0.1449   0.7938   -4.472     0.3702    0.0492
      2^10     9.083124    0.213026      9.067210    0.3050   0.8027   -4.521     0.3211    0.0525
      2^13    11.251559    0.193000     11.247524    0.4090   0.8083   -4.492     0.2908    0.0553
      2^16    13.404864    0.177947     13.404034    0.4786   0.8121   -4.470     0.2641    0.0517
      2^20    16.259958    0.162631     16.259872    0.5421   0.8156   -4.446     0.2357    0.0458
      2^30    23.348814    0.137224     23.348814    0.6324   0.8207   -4.396     0.1905    0.0354
    PASS
