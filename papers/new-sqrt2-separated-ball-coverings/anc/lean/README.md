# Lean 4 formalisation of the hand-proved core of the method

This folder contains a formalisation in Lean 4, with the Mathlib library, of the hand-proved steps that connect the computer certificates with the theorems of the paper:

- Lemma 7.1 for every degree, including the assertion about triples after it and the even-cycle argument in its proof, and Lemma 7.2, both in full,
- Proposition 7.3 in a model of cells, and the argument that a finite sequence of valid return-bound passes on a fixed grid cannot remove a bad walk,
- the identity of Lemma 3.2 for the two payment rules, and Lemma 4.7 from the numerical content of Propositions 4.4 to 4.6,
- Theorems 1 and 2, as a proof conditional on stated earlier results and finite incidence data.

The interval programs, their output, the fan propositions they establish and the production of the geometric data from a covering are not formalised (see the last section). No proof in the paper depends on these files, and they check no computation of the folders stage1 to stage4.

## Versions

- Lean 4.36.0 (file lean-toolchain: leanprover/lean4:v4.36.0), x86-64 Linux, compiler commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
- Mathlib at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (file lakefile.toml). The revisions of the dependencies of Mathlib (batteries, aesop, Qq, plausible, ProofWidgets4, import-graph, LeanSearchClient, lean4-cli) are pinned in lake-manifest.json.
- The Lean sources are UTF-8 text with mathematical symbols. With AXIOMS.txt, which lists the theorem names and so contains the two names P6.c0_eq and P6.c0_pos with a subscript zero, they are the only files of the ancillary folder that are not ASCII. This file writes symbols in ASCII (eta, tau, psi, theta, pi, sqrt, c0). All Lean names are in the namespace P6.

## Files

- The 26 modules Base, Active, Vertex, Split, Rounding, Mean, Quadratic, Corner, Endpoints, Joint, Costs, States, Walk, Constants, Prices, Fans, Chart, Passes, Payments, Patch, Equality, Packing, Boundary, Density, Cover and Counts, in this order of compilation (listed in check.sh and lakefile.toml).
- Audit.lean: it imports the top modules and contains one line #print axioms for every theorem and lemma declared in the modules, in the order of declaration, 172 lines in all. audit.py writes it (python3 audit.py write MODULES) and checks the output of Lean on it (python3 audit.py verify MODULES): the names reported must be exactly the declared names, in order, and no axiom other than propext, Classical.choice and Quot.sound may occur.
- AXIOMS.txt: the recorded output of Lean on Audit.lean. check.log: the recorded output of check.sh.
- check.sh and lean-local: the direct build route. lakefile.toml and lake-manifest.json: the Lake build route.

The sources contain no sorry, no axiom declaration and no native_decide, and the modules are compiled with autoImplicit off and warnings treated as errors. Hypotheses about geometry and certificates are ordinary arguments of the theorems.

## Build

Both routes need Mathlib at the pinned commit, already compiled. Each route was tested on x86-64 Linux with such a compiled copy present, read-only, and with network access disabled, and each took about one minute (two cores). The modules print 20 lines of the form 'P6.NAME' depends on axioms: [...] for the main statements while they are compiled.

**Direct route** (bash and Python 3). check.sh writes a subfolder .build next to the sources, so run it in a copy of this folder:

    P6_PACKAGES=/absolute/path/to/project/.lake/packages bash check.sh
    cmp .build/AXIOMS.txt AXIOMS.txt

P6_PACKAGES must be the .lake/packages directory of a Lake project that has compiled Mathlib at the pinned commit (it contains mathlib, batteries, aesop and the other dependencies, each with .lake/build/lib/lean). The Lean executable is LEAN_BIN if that is set, and otherwise toolchains/leanprover--lean4---v4.36.0/bin/lean under ELAN_HOME (by default $HOME/.elan). check.sh compiles the 26 modules one after the other with -DwarningAsError=true -DautoImplicit=false (through lean-local, which runs Lean at nice 10 with two threads, -M5120 and an address-space limit of 16 GiB), runs Lean on Audit.lean, runs python3 audit.py verify and copies the output of Audit.lean to .build/AXIOMS.txt. It uses no Lake, no download and no Git. Expected: the output of check.sh equals check.log (the Lean version line, one line 'Checking NAME.lean' per module, the 20 lines of the modules, and last 'Verified 172 theorem reports. Only standard axioms occurred.'), and .build/AXIOMS.txt equals AXIOMS.txt.

**Lake route** (Lake, normally through elan). In a copy of this folder:

    lake build
    lake env lean -DwarningAsError=true -DautoImplicit=false Audit.lean > audit.out
    cmp audit.out AXIOMS.txt

Tested: with the compiled dependencies already present in .lake/packages and without network access, lake build --no-cache (Lake 5.0.0 of Lean 4.36.0) ended with 'Build completed successfully (5868 jobs).', and audit.out was equal to AXIOMS.txt. Lake printed 26 warnings, all of the form 'NAME.lean: imports ... from package mathlib, which is designed for use with the module system', for the imports from Mathlib of Base, Constants, Packing and Rounding. They concern the file header and do not affect the result. Under an address-space limit of 16 GiB Lake 5.0.0 could not create its threads, so run it without such a limit or with a higher one (64 GiB worked). Not tested: obtaining the dependencies, which lake build does by cloning the repositories named in lake-manifest.json when .lake/packages is absent, and lake exe cache get, which downloads compiled Mathlib files. Without compiled Mathlib files, lake build compiles Mathlib from source, which takes much longer.

## Axioms

Every one of the 172 lines of AXIOMS.txt has the form

    'P6.NAME' depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib (propositional extensionality, the axiom of choice and the soundness of quotients). Level 1 of ../verify.py checks, without Lean, that AXIOMS.txt has one line for every theorem and lemma declared in the 26 modules, in order, that it names no other axiom, and that Audit.lean is the list generated from the declarations.

## The statements and the paper

The section and statement numbers are those of the paper.

**Lemma 7.1.** lemma71 (Rounding.lean) has the full conclusion, for every k >= 3. Fin k with modular addition models the cyclic index, Angles k is the pair of real vectors (eta, tau), and Grid holds the two integer lower bounds and the integer total N'. Admits is exactly the two closed unit boxes, the upper gap inequalities and the sum equation (the lemma has no lower gap inequality). Rounded consists of membership in the same polytope, integrality of the doubled entries, nonnegative integral losses, vanishing of both losses adjacent to every nonintegral width, and the condition that in each triple (tau_i, eta_i, eta_{i+1}) either all three entries are integral or exactly two are nonintegral and the gap inequality is tight. The conclusion is membership in the convex hull (Mathlib's convexHull) of the rounded points. angle_law (Joint.lean) extracts finite nonnegative weights summing to one, supported on rounded points, with the required coordinate means. even_cycle (Rounding.lean) strengthens the even-cycle step in the proof: for even k a point at which every width is nonintegral is not an extreme point of the polytope. The proof differs from the paper's: it moves along an available direction to the first new active inequality (Split.lean) and replaces the classification of chains by a count of ranks and incidences (Active.lean, Vertex.lean), which also covers odd cycles.

**Lemma 7.2.** lemma72 (Corner.lean) proves the three clauses for the six variables in the order t, h, z, h', z', a. Its hypotheses are a quadratic model M with remainder bound epsilon (struct Model), the cube bounds of the point s (cube s), the error inequality |psi(s) - M.eval s| <= epsilon at the given point (no feasibility is assumed at a rounded point), and Moments p S s, which says that the law p of the rounded point S has the six first moments s and the mixed moments of the pairs that the operation (7.3) retains. The conclusions are the pointwise lower bound M.flat s <= psi(s), the preservation of the mean, and affinity in the three angles (AngularAffine), for all real coefficients adding up to one when the other three entries agree. joint_moments (Joint.lean) proves Moments for the rounding of the paper, with the product law with endpoint weights (1 +- s)/2 constructed in Endpoints.lean.

**Proposition 7.3.** proposition73 (Walk.lean) is Proposition 7.3 in a model of cells: for a marking M with the axis marked at degree five, or with the axis unmarked and some member marked at degree four or six (Required M, which does not impose (M1) or (M2)), member costs c violating the target (not Target c), and cells C containing the fan with valid lower bounds for the members (ContainsFan C x r c), there is a closed walk of k arcs from these cells and this marking, in their graph, with the prescribed sum, cost at most theta and, at degrees four and six, a marked arc (Bad). Run.bad_walk (Chart.lean) is the same statement with physical chart coordinates, the interval of the half-axis, the cost formula of the paper and a local arc witness for every member. The run R has an angular denominator N, a positive height unit zUnit and a shift Q. The upper gap inequality comes from Chart and the angle sum 2 pi from Fan. R.Contains H requires the half-axis, heights, widths and gaps to be in the specified intervals and, for each member, a value of its cost expression at this point at most its cost (CellExpr, Costs.lean, with finite sums, nonnegative multiples and binary minima). The marking must agree with the marked bits of the fan. The sum is 2N - Q, and Q may be nonzero only at degree four. Corners and half states (States.lean), the expectation over the rounding (expectation) and the integrality of the walk sum (walk_balance) are proved, not assumed.

**Exhaustion.** exhaustion (Passes.lean) proves the implication for a fixed grid: if a run contains the fan and a finite sequence of valid return-bound passes (Passes, which may also enlarge the graph or lower costs) leaves no live arc, the fan satisfies its target. The return estimates and the retention test of each pass are assumed for every applicable arc.

**Lemma 3.2.** lemma32_identity (Payments.lean) proves the cancellation Y + sum of the payments = 0 for the two payment rules (PaymentRule): a nonempty set of recipients in the unmarked case and the redistribution formula on F in the marked case. The initial prices, the correction p and the unflagged set are parameters. The bound c2 on individual payments is not part of this statement. It is an input, needed only on incomplete fans.

**Lemma 4.7.** Fan.lemma47 (Fans.lean) concludes that the sum of the P is at most -m at degree five, at most -mq/5 at degrees four and six, and at most 0 otherwise, for every degree n >= 3, with q the number of marked members and m = 1/10000 (written as sum of pay <= -charge). Its hypotheses are f.Inequalities, the numerical content of Propositions 4.4 to 4.6 after their specialisation to the actual fan (using Lemma 4.3 at degree six), and f.ByDegree, the individual price inequalities used at degree three, at degree seven or more, and for unmarked members at degrees four and six. The conversion of the targets, the cancellation and the exact comparison of -210/2^21 with -m are proved (Fans.lean, Prices.lean).

**Theorem 2(i).** theorem2i (Density.lean) proves (4/3 pi) N(x, r+2) >= d_B (4/3 pi) r^3 + c0 (e5 + i/5) - c1 r^2 for every point x and every r >= 1, where N(x, r+2) counts the centres in a closed ball and c1 is an explicit, deliberately loose function of c2. Its hypotheses are BallData C x r P, the geometry of the ball (regions of diameter at most two meeting and covering the ball, their volumes, ordered vertex lists from the centres, edge endpoints and midpoints, a missed region for every incomplete fan, and the decomposition and nonoverlap of solid angles at a vertex), P.Facts, the facts about the finite family of tetrahedra P (marked bits equal to the existence of a degree-five edge, f.ByDegree and f.Inequalities at every edge, and the payment rules), and P.BoundaryBound c2, the bound c2 on payments on incomplete fans. The packing estimates (Packing.lean) and the boundary estimate (Boundary.lean) are proved.

**Theorem 2(ii).** Patch.theorem2ii (Patch.lean) proves (4/3 pi) n - d_B v >= c0 (e5 + i/5). Here P.Periodic means that every edge is counted and all fans are complete, and the solid-angle total 4 pi n, the volume total v and the incidence data of the quotient are inputs.

**Theorem 1.** Centres.theorem1_density (Density.lean) proves delta* >= 5 sqrt5/32 and (4/3 pi) delta* >= 5 sqrt5 pi/24, with delta* the lower limit as R tends to infinity of the infimum over all x of N(x, R)/((4/3 pi) R^3). Its hypothesis Centres.HasPatches c2 assumes, for every x and every r >= 1, a finite family with its BallData, Facts and payment bound c2. This is where the paper uses the existence of the Delaunay triangulation of a covering and earlier results. Centres.theorem1_balls (Cover.lean) proves the lower density bound 5 sqrt5 pi/24 for the family of unit balls at each fixed observation centre, counting the volumes of the intersections of the unit balls with the observation ball with multiplicity. Patch.periodic_equality (Equality.lean) proves that a periodic family with n/v = 5 sqrt5/32 and v > 0 is of bcc type, with Patch.Reference supplying Proposition 2.3(i) for arbitrary local labels, the angles of D0 and the pattern of its two opposite long edges. Patch.theorem1_periodic (Cover.lean) concludes that an isometry carries the centres onto the explicit lattice of the corners and body centres of cubes of side 4/sqrt5. Its last hypothesis is that bcc type of these representatives implies this congruence of the given centres. The identification with the triangulation and the application of [A1, Lemma 8.4] are external inputs.

The other theorems of the modules are the steps of these proofs. The second column of the following list says where they are used.

| Module | Content |
|---|---|
| Active, Vertex, Split, Rounding | the polytope of Lemma 7.1, locked points, incidence counts, the descent to rounded points |
| Mean, Endpoints, Joint | finite laws, the product law of the rounding and its moments |
| Quadratic, Corner | the quadratic model and Lemma 7.2 |
| Costs, States, Walk, Chart, Passes | cost expressions, corners and half states, walks, charts and passes (Proposition 7.3) |
| Constants, Prices, Fans, Payments | the constants, Lemma 2.2, Lemma 4.7 and Lemma 3.2 |
| Patch, Counts, Packing, Boundary, Density, Cover, Equality | Theorem 2, the density of Theorem 1, the covering, and the case of equality |

## What is not formalised

- The interval programs of stage1 to stage4, their output and Propositions 2.3, 4.4, 4.5, 4.6 and 6.3. Lemma 4.7 assumes the specialisations of Propositions 4.4 to 4.6 to the actual fan and the individual price bounds described above. Proposition 7.3 starts from cells with valid cost bounds. Exhaustion also requires valid passes.
- The dynamic programming, grouping of heights, symmetries, refinement and splitting of intervals, integer arithmetic and graph construction of the passes, and the manifests of the runs. There is no inference from a PASS line printed by a program.
- The selection of a table of coefficients by spoke pair or rim bit, the upper price choices and the construction of the cost models, and the price table and eligibility tests used in Lemma 4.7.
- The construction of the geometric data from a covering: the Delaunay triangulation and its list of edges, the charts, admissibility, link distances and the list of cells, the regions of BallData, and for Theorem 2(ii) and the case of equality the lattice action, the existence of representatives and the solid-angle and volume totals.
- Proposition 2.3(i) in the case of equality (an input through Patch.Reference) and the rigidity result [A1, Lemma 8.4] (an input of Patch.theorem1_periodic).
