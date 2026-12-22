Isoperimetry for five-polytopes and the biorthogonal code in dimension five
Wren Aquila, December 2026

Reproduction
------------

Extract source.zip into an empty directory. In that directory, use a
Python environment with the two packages in anc/requirements.txt. For
example, on a Unix system with Python 3.14, run

    python3 -m venv env
    env/bin/python -m pip install -r anc/requirements.txt
    env/bin/python -IBu anc/replay.py

A successful run ends with PASS complete. No downloads take place
during the computation. The four programs run in sequence. Optimised
Python with assertions disabled is rejected. For the document run
pdflatex on main.tex three times.

The replay begins by comparing SHA-256 digests of the manuscript,
the auxiliary programs and the dependency list with the distributed
values. Any change to a printed constant, or even to whitespace in
main.tex, therefore stops the replay. The digests identify the exact
source edition. The mathematical assertions are separate.

    estimates.py   Rational inequalities for Sections 7 and 8
    algebra.py     Symbolic identities and independent moment integrals
    cube.py        Integer intervals for the constant weight
    profiles.py    Real balls for all 260 truncated profiles and exact
                   rational moments from the generating function

The programs can also be run separately. As negative controls, the
following two commands remove the quadratic edge term. Both must fail.
The cube calculation tries the middle interval first. The truncated
calculation tries the upper continuation first.

    env/bin/python -IBu anc/cube.py --affine
    env/bin/python -IBu anc/profiles.py 0 --affine

The argument for exact contact is in Section 4. The derivative match
in Section 5.3 is tested for both coefficients of the affine function.
