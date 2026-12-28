# Ancillary checks

These four programs check, in exact arithmetic, the identities and finite facts that the proofs in the paper use. None of them is part
of a proof. Each program prints one line `ok  <what>` per check, raises an exception at the first failing check, includes controls
(planted false statements that the same check must reject, reported as `ok  control detected: ...`), and ends with a summary line. The
exit status is 0 only on success. The output is deterministic and contains no timestamps or paths. Each program refuses to run under
`-O` or `-OO`, since its checks are assertions.

Run each program from the paper's source directory as shown, or from inside `anc/` as `python3 -I -B <name>.py`. Each program is
self-contained and reads and writes no files.

All four programs use only the Python standard library (integers, `fractions.Fraction`, and small exact classes built on them).
Tested with Python 3.14.4. Runtimes are CPU times measured with `nice -n 10 python3 -I -B` on one core, from both directories, with
identical output.

The subdirectory `lean/` contains a formalisation in Lean 4, with the Mathlib library, of Theorem 4 and of Theorem 5 without
its last sentence (Remark 8.9 of the paper). It has its own `lean/README.md` and is described in the last section of this file.

## Which statements are checked

| statement of the paper | script |
|---|---|
| (1.1), V_d^2 and 1/V_d^2 for d = 2 through 6, and the density for d = 2, 3, 4 | check_adstar.py, with the d = 3 density in check_inequality.py |
| Lemma 3.1, the simplices T_pi at 0: distinct, translation classes, volume covol/d!, the edges at 0 | check_adstar.py, check_selling.py |
| identity (3.1), \|x\|^2 = sum lambda_ij (n_i - n_j)^2 | check_selling.py |
| Lemma 3.2 and identity (3.2), \|x\|^2 - l_pi(x) = sum lambda_ij d_ij (d_ij - 1) >= 0 | check_selling.py (obtuse superbases), check_adstar.py (A_d^*), check_bcc.py (bcc) |
| Lemma 3.3, the A_d^* identities: centroid = circumcentre, R^2 = d(d+2)/12, the gap 2, the covolume, the averaged edge matrix | check_adstar.py |
| Theorem 4, the opposite-edge inequality vol(T) <= vol(D0)(1 + (pi - alpha - alpha')/5): the data of D0 and the identities of Step 5 of the proof | check_inequality.py |
| Remark 7.2, the identities for phi_k, its derivative, p(s) + 1, the endpoint limit and the slope and regular point used for m_0 | check_inequality.py |
| the weights beta of Section 8 (positivity, a full ring weighs 2) | check_inequality.py |
| Lemma 8.2, valences and edge types of the triangulation T(v) | check_selling.py (every superbase met), check_bcc.py (K_3) |
| Remark 8.6, the count of eight points (and (4 pi/3) 2^3/V = 11.708...) | check_bcc.py |
| Lemma 9.2, distances and cliques in the bcc lattice | check_bcc.py |
| the comparisons of square roots in Section 9 (b = sqrt(8/5) - 1) | check_bcc.py |
| Lemma 10.1, Selling's reduction | check_selling.py |
| Theorem 7, Bambah's inequality 125 covol^2 <= 1024 mu^6, with equality for bcc, and the twelve incidences of its proof | check_selling.py |

## check_inequality.py (standard library)

    python3 -I -B anc/check_inequality.py

Exact arithmetic of three kinds: fractions, numbers p + q sqrt5 with rational p, q (signs decided by squaring), and rational
functions of T = tan(sigma/2) with rational coefficients in lowest terms, with sin = 2T/(1+T^2), cos = (1-T^2)/(1+T^2),
d/dsigma = ((1+T^2)/2) d/dT and d atan(u) = du/(1+u^2). The program first checks the trigonometric parametrisation and
the derivatives of sin, cos and tan. It applies the arctangent rule. Every identity in the coefficient k is checked
for its k-free part and its coefficient of k. Checked: the data of D0 (integer arithmetic on the copy sqrt5 D0), the constants c, V
and (4 pi/3)/V, the derivative identities and (4 - 3s^2) phi_k'(sigma) = (4/3) p(s) + 8k, the sign analysis of psi and
psi(2/sqrt5) = 0, phi(atan 2) = (5 + pi) c, the identities and curve data of Remark 7.2, the positive splitting with rational bounds
1979/630 < pi < 22/7, and the forced coefficient: on the inscribed disphenoids D(sigma) one has vol + k(alpha + alpha') = phi_k(sigma),
and at tan(sigma) = 2, that is T = (sqrt5 - 1)/2, phi_k' = 5(k - c) exactly (the derivative computed from the coordinates of D(sigma)
agrees). Facts that involve pi only through atan(1) = pi/4, atan(+infinity) = pi/2 or arccos are reduced to their algebraic content,
and the reduction is stated in a comment in the program.

Runtime: under 0.1 seconds. Expected last line:

    check_inequality.py: all 49 checks passed, 6 controls detected

## check_adstar.py (standard library)

    python3 -I -B anc/check_adstar.py

For d = 2, ..., 6, in the normalisation |v_i|^2 = d, v_i.v_j = -1 (realised by b_i = (d+1) e_i - (1, ..., 1) up to the factor
sqrt(d+1)): w_j.w_k = j(d+1-k), centroid = circumcentre, R^2 = d(d+2)/12, the edge sum (d+1)^2 R^2, the averaged edge matrix
((d+1)^2 R^2/d) times the identity on the hyperplane, distinctness, the d! translation classes and the volume covolume/d!, the facet
pairing at 0, the edges at 0, the empty-sphere identity (as an identity of polynomials and on a box), the smallest positive power 2
and the ratio 1 + 24/(d(d+2)), the squared covolume (d+1)^(d-1) and V_d^2 = (d+1)^(d-1) (12/(d(d+2)))^d (1024/125 for d = 3). The
boxes are the lattice points whose coefficients, taken with minimum 0, are at most 4, 3, 2, 2, 1 for d = 2, 3, 4, 5, 6. Every box
contains all points with coefficients in {0, 1}, which decide the zero set and the smallest positive value (a coefficient difference
of absolute value at least 2 contributes at least 2).

Runtime: about 11 to 20 seconds. Expected last line:

    check_adstar.py: all 108 checks passed, 20 controls detected

## check_bcc.py (standard library)

    python3 -I -B anc/check_bcc.py

The bcc lattice {x in Z^3 : x1 = x2 = x3 mod 2}, unscaled: the superbase, the 24 Delaunay tetrahedra at the origin, edge valences 4
and 6 with the valence-4 edges opposite, squared edge lengths 3, 3, 3, 3, 4, 4, squared circumradius 5/4 and the next shell 13/4 (by
the identity, for every lattice point, and on a box), the squared norms 3, 4, 8, 11, 12, 16 up to 16, the cliques 1, 14, 36, 24 of
the graph of squared distances 3 and 4 with no 5-clique and the 4-cliques equal to the Delaunay tetrahedra (with the common
neighbours (1, +-1, +-1) of 0 and (2, 0, 0) used in the proof of Lemma 9.2), the count of Remark 8.6 (exactly 8 lattice points at
squared distance at most 5 from z = (1, 1/2, 0), at 5/4 and 13/4, the next at 21/4, and 11.708 < (4 pi/3) 2^3/V < 11.709 with pi
enclosed through Machin's formula), and the inequalities for b = sqrt(8/5) - 1, each reduced to rational comparisons by squaring.

Runtime: about 0.2 to 0.3 seconds. Expected last line:

    check_bcc.py: all 47 checks passed, 4 controls detected

## check_selling.py (standard library)

    python3 -I -B anc/check_selling.py

On a fixed family of 169 lattices (Z^3, fcc, bcc in three bases and scaled by 3, three prism lattices with a hexagonal layer, and
160 random integer bases from a fixed linear congruential generator): Selling's reduction, the identity
|x|^2 = sum lambda_ij (n_i - n_j)^2, the empty-sphere identity for all 24 orders, the valences and edge types, the six tetrahedra with
pi(3) = 3 adding up to the determinant and their twelve incidences with the three classes of L-edges, the exact squared circumradii,
and Bambah's inequality 125 covol^2 <= 1024 mu^6 with equality exactly for the members similar to bcc. The valences and edge
types are checked for every superbase met during the reduction, not only the first and the last. The emptiness test on a box, whose
control must reject the superbases with a positive product, is also required to accept one order of every reduced superbase. Every
squared circumradius is compared with the squared norm of the centre computed in ambient coordinates.

Runtime: about 5 to 10 seconds. Expected last line:

    check_selling.py: all 17 checks passed, 2 controls detected

## lean/ (Lean 4 and Mathlib)

    cd anc/lean
    lake exe cache get
    lake build

Lean 4.36.0 and Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with the revisions of all dependencies pinned in
`lean/lake-manifest.json`. The 24 modules formalise Theorem 4, including the case of equality in the words of the paper (the
theorem `BCC.sharp_congruence`, with `BCC.sharp` for the labelled form and `BCC.attained` for the equality configuration), and
Theorem 5 without its last sentence (the theorem `BCC.Mesh.nonperiodic`). `#print axioms` on these theorems reports exactly
`propext`, `Classical.choice` and `Quot.sound`. The command that prints them, the expected output and the correspondence
between the formal statements and the theorems of the paper are in `lean/README.md`.
