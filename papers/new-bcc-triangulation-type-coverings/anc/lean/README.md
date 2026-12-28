# Lean 4 formalisation of Theorem 4 and of Theorem 5 without its last sentence

This directory contains a formalisation in Lean 4, with the Mathlib library, of

- Theorem 4 of the paper (the opposite-edge inequality), including the case of equality, and
- Theorem 5 of the paper except its last sentence. The last sentence, about triangulations that are invariant under a lattice
  of translations, is not formalised.

The files also prove intermediate results, including Lemma 8.1. No proof in the paper depends on these files.

## Versions

- Lean 4.36.0 (file `lean-toolchain`: `leanprover/lean4:v4.36.0`).
- Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (file `lakefile.toml`).
- The revisions of the dependencies of Mathlib (batteries, aesop, Qq, plausible, ProofWidgets4, import-graph,
  LeanSearchClient, lean4-cli) are pinned in `lake-manifest.json`.

## Build

From this directory, with `elan` installed (it selects the toolchain named in `lean-toolchain`):

    lake exe cache get
    lake build

The first command downloads the prebuilt Mathlib files for the pinned commit, where they are available. Without it `lake build`
compiles Mathlib from source, which takes much longer. The build compiles the 24 modules listed in `lakefile.toml`. It must
report no error and no declaration that uses `sorry`, and its last line must be `Build completed successfully`, followed by the
number of jobs (5922 on the test machine). Lake also prints, for each import from Mathlib, a warning that the imported file "is
designed for use with the module system". These warnings recommend a newer file header and do not affect the result. On the test
machine (Linux, x86_64, with the prebuilt Mathlib files already present) the build took about one minute.

## Axioms

After the build, run from this directory

    lake env lean --stdin <<'EOF'
    import Equality
    #print axioms BCC.sharp
    #print axioms BCC.sharp_congruence
    #print axioms BCC.attained
    #print axioms BCC.Mesh.nonperiodic
    #print axioms BCC.dihedral_projection
    #print axioms BCC.rigid
    #print axioms BCC.moves_vertices
    EOF

The expected output is exactly

    'BCC.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BCC.sharp_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BCC.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BCC.Mesh.nonperiodic' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BCC.dihedral_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BCC.rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BCC.moves_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib. The sources contain no `sorry`, no `axiom` declaration and no
`native_decide`.

## The statements and the paper

The statements are in `Statements.lean` and `Equality.lean` (other definitions in `Basic.lean`, `Volume.lean`, `Mesh.lean` and
`Density.lean`). The sources use Unicode, and this file writes their names in ASCII: `R` is the blackboard bold R, `mu` and
`sigma` are the Greek letters, `D0` is D with subscript 0, `~=` is the congruence sign and `o` is composition of functions.
`E` is `EuclideanSpace R (Fin 3)`, that is R^3 with the Euclidean norm, and `Tet` is `Affine.Simplex R E 3`, an indexed
family of four affinely independent points of R^3. For `s : Tet` the set `s.closedInterior` is the closed convex hull of the
four vertices, and `volume.real` is Lebesgue measure.

The roots are the following four theorems.

**`BCC.sharp_congruence` is Theorem 4 with the case of equality in the words of the paper,** and **`BCC.sharp` is the same
inequality with the case of equality in labelled form.** Both are stated in the scale mu (any mu > 0), for a tetrahedron `s`
whose convex hull lies in the closed ball `closedBall O mu` with an arbitrary centre `O`. Theorem 4 is the case mu = 1, and the
paragraph after Theorem 4 gives the other scales.

- The permutation `sigma` relabels the vertices as `p = s.points o sigma` and so selects the two opposite edges e = p0 p1
  and e' = p2 p3. Every pair of opposite edges arises in this way, and the theorems hold for every `sigma`.
- The angles alpha and alpha' are `dihedral (p 0) (p 1) (p 2) (p 3)` and `dihedral (p 2) (p 3) (p 0) (p 1)`. Here
  `dihedral A B C D` is the angle between the cross products (B - A) x (C - A) and (B - A) x (D - A). The theorem
  `BCC.dihedral_projection` shows that it is the angle between the components of C - A and D - A orthogonal to B - A, that is,
  the interior dihedral angle of the tetrahedron at the edge AB.
- The constant `16/(15*sqrt 5)` is vol(D0).
- The tetrahedron `D0 mu` is mu D0 with the vertices in the order (2, 0, 1), (-2, 0, 1), (0, 2, -1), (0, -2, -1), each
  multiplied by mu/sqrt 5, so its long edges are the edges 01 and 23.
- In `BCC.sharp_congruence` (file `Equality.lean`) equality holds if and only if there is an affine isometry `f` of R^3 (a
  congruence, Mathlib's `AffineIsometryEquiv`, reflections included) that maps the closed tetrahedron onto the convex hull of the
  vertices of `D0 mu` and maps the endpoints of e and of e' onto the endpoints of the two long edges, either e to the edge 01
  and e' to the edge 23 or e to the edge 23 and e' to the edge 01. An affine map takes the segment between two points onto the
  segment between their images, so this is the statement that `f` takes e and e' to the two long edges.
- In `BCC.sharp` equality is stated as `p ~= D0 mu` (Mathlib's `Congruent`): the six distances between the points `p i` equal
  the six distances between the corresponding vertices of `D0 mu`. `BCC.moves_vertices` (file `Rigid.lean`) shows that two
  families in R^3 with the same finite index set have equal pairwise distances if and only if an affine isometry of R^3 maps
  each point to its counterpart. `BCC.rigid` restates equality with such an isometry, taking each `p i` to the vertex of index i
  of `D0 mu`. `BCC.sharp_congruence` is derived from `BCC.sharp`, `BCC.moves_vertices` and the description of `D0 mu` by its
  six distances in `Frame.lean`.

**`BCC.attained`** says that for every mu > 0 the four vertices of `D0 mu` lie at distance mu from the origin, that its volume
(computed as the absolute value of the triple product divided by 6) is mu^3 times 16/(15 sqrt 5), and that it attains
equality in the bound for the edges 01 and 23. So the hypotheses of Theorem 4 can be met and the equality case is not empty.

**`BCC.Mesh.nonperiodic` is Theorem 5 without its last sentence.** The hypotheses are as follows.

- A `Mesh` is a triangulation of R^3 in the sense of the paper. `cells` is a set of tetrahedra, `unique` says that a
  tetrahedron is listed once (two cells with the same vertices are equal), `covers` says that the cells cover R^3 and `finite`
  that every ball meets only finitely many cells. The condition `face` says that the intersection of two cells is contained in
  the convex hull of their common vertices. Since that hull is always contained in the intersection, this is the same as the
  condition that two simplices are disjoint or meet in a common face of both.
- `LocalType` is the condition that the triangulation is of bcc type. Each cell chooses a labelling `sigma` of its vertices,
  which selects two opposite edges (the edges 01 and 23 after relabelling). For any two distinct vertices p, q of the cell the
  number of cells having both p and q as vertices (`fan p q`) must be 4 if pq is one of these two edges, and 6 otherwise. In a
  triangulation a tetrahedron contains an edge pq of another tetrahedron exactly when p and q are among its vertices, so this
  number is the valence of the paper.
- The radius satisfies `0 < mu`. `Fits mu` says that each cell lies in a closed ball of radius mu. Its centre may vary by cell.
- `M.sites` is the vertex set P.

The four conclusions are, in order:

1. the count (the displayed inequality in Theorem 5) for every x and every r >= 2 mu, with V = 32/(5 sqrt 5). Here
   N_P(x, r) is `(P intersected with closedBall x r).ncard`. Since `ncard` is the number of elements of a finite set and 0
   for an infinite set, the bound also shows that these sets are finite when r > 2 mu.
2. delta_*(P) >= 1/(mu^3 V). The definition `siteDensity` is the uniform lower density delta_*(P) of the paper, the lower
   limit as r tends to infinity of the infimum over x of N_P(x, r)/((4 pi/3) r^3), with values in [0, infinity].
3. every point of R^3 is within distance mu of a point of P, so the balls of radius mu centred at P cover R^3.
4. the lower density of this family of balls is at least 5 sqrt 5 pi/24. The definition `ballDensity` is the lower density
   of Section 2 of the paper, the lower limit as r tends to infinity of the infimum over x of the sum over p in P of
   vol(B(p, mu) intersected with B(x, r)), divided by (4 pi/3) r^3.

The declaration names `theoremD`, `theoremD_measure` and `theoremE_count` in `Opposite.lean`, `Volume.lean` and `Result.lean`
belong to Theorem 4 and to the count of Theorem 5. `BCC.Mesh.vertex_counts` in `Link.lean` proves Lemma 8.1.
`BCC.Mesh.angle_sum` in `Result.lean` proves that the dihedral angles around each L-edge (an edge of valence 4) add up to
2 pi, as used in the proof of (1.4). Both use `BccType`, with the L-edges labelled 01 and 23 in each cell.

The formal proofs follow the plan of Sections 7 and 8 of the paper, but some steps are argued differently. Lemma 8.1 and the
sum of the dihedral angles around an L-edge are proved for meshes of bcc type by counting intersections with suitably
chosen lines, without the solid angle formula.

## Files

| file | content |
|---|---|
| `Basic.lean` | R^3, the cross product, the triple-product volume, `dihedral`, `D0` and the bound |
| `Angles.lean`, `Profile.lean`, `Scalar.lean` | angle comparisons and the one-variable analysis of Steps 2 to 5 of the proof of Theorem 4 |
| `Cross.lean`, `Projected.lean`, `Geometry.lean`, `Frame.lean`, `Ball.lean` | cross products, the angle convention, Steps 1 and 2, the ball estimate of Step 3 and the equality case |
| `Opposite.lean`, `Volume.lean` | Theorem 4 for four points and for a simplex with Lebesgue volume |
| `Mesh.lean`, `Incidence.lean` | triangulations, stars and fans, and finite double counts |
| `Tangent.lean`, `Link.lean` | the vertex counts of Lemma 8.1 |
| `Sweep.lean`, `Circle.lean`, `Sector.lean` | geometric ingredients for the angle sum around an L-edge |
| `Counting.lean`, `Result.lean` | the weights beta of Section 8, the angle sum around an L-edge and the count of Theorem 5 |
| `Density.lean` | the two lower densities and the covering |
| `Statements.lean` | the roots `BCC.sharp`, `BCC.attained` and `BCC.Mesh.nonperiodic` |
| `Rigid.lean` | equal pairwise distances and affine isometries (`BCC.moves_vertices`, `BCC.rigid`) |
| `Equality.lean` | the root `BCC.sharp_congruence`, Theorem 4 with the case of equality in the words of the paper |
