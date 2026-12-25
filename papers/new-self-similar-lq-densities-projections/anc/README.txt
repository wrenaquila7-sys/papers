Ancillary file for "Sharp L^q densities for non-homogeneous self-similar
measures and projections without separation" (Wren Aquila, December 2026).

check.py   Exact checks of the algebraic identities used in the paper.
           Requires Python 3.8 or later (standard library only), with
           assertions enabled. Run:

               python3 check.py

           Running time: typically under one second. The script uses exact
           rational arithmetic, except for the last block, which locates the
           solution of a = H(a) in floating point. It checks:

           1. identity (3.4), the differences (3.5) and the inverse of the
              map Theta of (3.6), for k = 2, ..., 8
           2. the coincidence of the two words in the proof of Theorem 1.3
              at b = 3/4, a S(b) = 1, for m = 3, ..., 40
           3. the effect of merging two equal words on the function B
           4. the bound (4.6)
           5. the recurrence and the determinant in the proof of
              Proposition 11.1
           6. identity (9.5)
           7. the weights of Remark 9.4
           8. the product structure of the sections in the proof of
              Theorem 1.7, and the value 0.7729... of the threshold

Expected output (9 lines):

1. identity (3.4), differences (3.5) and inverse of Theta: ok for k = 2..8
2. the words 1 2^m 1 and 2 1 1 2^(m-1) coincide on a S(b) = 1: ok for m = 3..40
3. merging two equal words adds (2^q - 2) P^q (a^2 b^m)^(1-q): ok
4. bound (4.6): ok for alphabets of size 2, 3 and n <= 12
5. recurrence, determinant and recovery of Im z: ok
6. identity (9.5): ok on 2384 pairs of a word and a prefix
7. Remark 9.4: p1 + 3 p2 = 1 and p1^2 + 3 p2^2 = 1/2: ok
8. sections contain the product sets, and a = H(a) at a = 0.7729078
all checks passed

The proofs in the paper do not depend on this file.
