# Discrete monotonicity of residue counts: failure from rank four, and the moduli 2 and 3 in rank three

Wren Aquila, December 2026. Second version, with one credit sentence corrected on 26 December 2026.

## Files

- `note.tex`, `note.pdf`: the note, 12 pages. Three runs of `pdflatex note.tex` rebuild the PDF. The source sets
  `\pdfinfoomitdate` and `\pdftrailerid{}`, so repeated builds with the same TeX installation give the same file.
- `verify.py`: the finite computations quoted in the note. Python 3, standard library only, exact integer and rational
  arithmetic. `python3 verify.py` takes about a minute on one thread (`python3 verify.py --quick` skips part (8) and takes
  about ten seconds). It stops with an error at the first failed assertion. Parts (1)-(4) are the script of the first
  version, unchanged.
- `classes.c`, `colour.c`: the two programs for Proposition 9.1, written independently and organized differently.
  Build with `gcc -O2 -o classes classes.c` and `gcc -O2 -o colour colour.c`. One thread, no input files, constant memory
  (under 60 MB and under 4 MB).

## Changes from the first version

The first version (title "The discrete monotonicity property fails from rank four") consisted of Sections 1-5. The second
version adds Theorem 1.3, Corollary 1.4 and Sections 6-9, which prove the comparison of the moduli 2 and 3 in rank three.
It also changes the title, the abstract and the sentences of Sections 1 and 5 that said that rank three was open, and it
moves the definition of lattice-convex sets from Section 2 to Section 1. The statements of the first version keep their
numbers.

## Correction of 26 December 2026

One sentence at the start of Section 6 said that Lemmas 6.1 to 6.4 are taken from Fang's Section 3. For Lemma 6.3 that
said more than Fang's text states. The sentence now reads "Lemmas 6.1, 6.2 and 6.4, and the change of lattice in Lemma 6.3,
are taken from Fang". Nothing else in the note changed, and every number is as before.

## What the note proves

- Theorem 1.1. For all d >= 1 and r >= 2 there is a d-simplex S_{d,r} whose lattice points meet every residue class
  modulo r but one and every residue class modulo r+1 but d+1.
- Proposition 2.1, an argument that goes back to Xue and was carried out in rank three by Fang and in every rank by
  Badalov: a convex body whose lattice points miss a class modulo r misses at least d+1 classes modulo r+1. So the
  simplices of Theorem 1.1 are extremal.
- Corollary 1.2. When d+1 < (1+1/r)^d, the simplex S_{d,r} violates the discrete monotonicity property of Malikiosis
  for the full lattice, between the moduli r and r+1. For r = 2 this happens exactly when d >= 4.
- Proposition 4.1. An explicit simplex K in R^4 with 125 lattice points meets 15 of the 16 classes modulo 2 and 76 of
  the 81 classes modulo 3, and 76/81 - 15/16 = 1/1296.
- Corollaries 5.1 and 5.2. The failure occurs for subgroups of rank four in every dimension d >= 5, the ratio of the
  two normalized counts is unbounded as the rank grows, and there are 0-symmetric examples (a subgroup of rank four in
  R^5, and the full lattice in R^7).
- Theorem 1.3. A lattice-convex set A in Z^3 satisfies N_3(A)/27 <= N_2(A)/8. If N_2(A) = 5 then N_3(A) <= 16, and if A
  misses two classes modulo 2 then N_3(A) <= 18, with equality for a prism with 18 lattice points.
- Corollary 1.4. The comparison of the moduli 2 and 3 in the discrete monotonicity property holds for every subgroup of
  rank at most three and fails for suitable subgroups of every rank at least four.
- Remarks 5.3, 5.4 and 9.2. None of this contradicts the conjecture of Betke, Henk and Wills. For K the bound of that
  conjecture is 1296, against 125 lattice points. Whether the property holds in rank three for the other pairs of
  moduli is open.

## What verify.py computes

1. The simplex K of Proposition 4.1 (as in the first version).
2. The simplices S_{d,r} of Theorem 1.1, Example 3.2 and Corollary 5.1(b) (as in the first version).
3. Remark 5.3: the moduli q_1 = ... = q_4 = 6 of K (as in the first version).
4. Corollary 5.2: the 0-symmetric bodies K_4 and K_6 (as in the first version).
5. The small finite facts used in Sections 6-8: three points of F_2^3 and their plane, the sets O of Lemma 6.4, the
   subsets of F_2^2 in Lemma 8.2, the 117 lines of F_3^3 and the zero sums of three elements, the line counts in the
   affine plane of order 3 used in Lemma 8.3 (for every subset of the plane), the sumsets in F_3 of Lemma 8.4, the orders of
   GL_3(F_2), GL_3(F_3) and of the affine group of F_3^3, and the lattice 2Z x 2Z x Z of Section 8.
6. Theorem 1.3: the example T x {0,1,2} (N_2 = 6, N_3 = 18, and its three sets C_tau), the arithmetic of the proof, and the
   octahedron of the introduction (N_2 = 5 and lattice width four, by an exact width test with two controls).
7. The numbers in the proof of Proposition 9.1: the admissible sets by size, the 8 orbits, the 1892124 pairs.
8. Proposition 9.1 by a third search, with the controls 19 under (i)-(iii) and 21 under (i), (ii).

## The programs and their expected outputs

`classes t li lip` counts the triples (C1, C2, C3), with |C1| >= |C2| >= |C3| and C1 an orbit representative, that satisfy
(i), (ii), and (iii) if li = 1, and (iv) if lip = 1, and have at least t points in the union. Each run takes a few seconds.

| command | output (last field) | meaning |
|---|---|---|
| `classes 19 1 1` | `C1-orbits=8 pairs=1892124 ... : 0` | Proposition 9.1 |
| `classes 20 1 0`, `classes 19 1 0` | `0`, `16` | under (i)-(iii) the largest union has 19 points |
| `classes 22 0 0`, `classes 21 0 0` | `0`, `3` | under (i), (ii) the largest union has 21 points |
| `classes 18 1 1` | `31431` | unions of 18 points occur under (i)-(iv) |

`colour CAP MAXU PRINT LIPLUS MODE` enumerates, up to the normalisation described in its header, the triples with
|Ci| <= CAP and at most MAXU points outside the union that satisfy (i) ("leaves"), and counts those that also satisfy (iii),
and (iv) if LIPLUS = 1 ("ok"). MODE 0 covers the triples of pairwise disjoint sets, MODE 1 the others.

| command | leaves | ok | meaning |
|---|---|---|---|
| `colour 8 8 0 1 0` | 29821446 | 0 | Proposition 9.1, disjoint sets (about 3.5 min) |
| `colour 8 8 0 1 1` | 3332064 | 0 | Proposition 9.1, other triples (about 3 min) |
| `colour 8 5 0 0 0`, `colour 8 5 0 0 1` | 0, 0 | 0, 0 | under (i), (ii) no union has 22 points |
| `colour 8 6 0 0 0`, `colour 8 6 0 0 1` | 1008, 24 | 0, 0 | unions of 21 points occur under (i), (ii) |
| `colour 8 7 0 0 0`, `colour 8 7 0 0 1` | 396162, 19068 | 0, 0 | under (i)-(iii) no union has 20 points |
| `colour 8 8 0 0 0`, `colour 8 8 0 0 1` | 29821446, 3332064 | 7632, 618 | unions of 19 points occur under (i)-(iii) |
| `colour 8 9 0 1 0`, `colour 8 9 0 1 1` | 492217470, 149413062 | 106740, 134454 | unions of 18 points occur under (i)-(iv) (about 20 and 10 min of CPU) |
| `colour 6 9 0 1 0` | 2231964 | 576 | the same with all three sets of size at most 6 (about a minute) |
