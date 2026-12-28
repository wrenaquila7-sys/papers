# Arithmetic checks for the three-site bound

The paper contains the full proof. The optional program checks selected
arithmetic and identities transcribed into the code, using integers and
fractions. It reads no manuscript or data files and needs only the
Python 3 standard library. It does not check the degree bounds that
justify the interpolation, which can be read off the formulas, or the
calculus estimates, which are proved in the paper.

Run from this directory with assertions enabled.

    python3 check.py

All four groups should print PASS and the exit status should be zero.
An assertion failure is an error. The checks cover the following points.

* Section 1 gives the determinant and the constants in the short-period test.
* Section 2 uses the six vertical differences, the cyclic and horizontal
  averages, Heron's identity and the value at the stationary point.
* Section 3 uses strict comparisons involving the planar lattice bound,
  both cases for the two same-layer edge orbits, and the area threshold.
* Section 4 truncates the search for representatives, evaluates the
  lower-bound table for both rows, computes the remainders dropped for
  the first four pairs, counts the nine pairs and checks the endpoint
  comparisons.

For identities in variables of degree at most two in each variable,
the script uses interpolation on three rational values per variable.
For affine identities it compares values at zero and the unit vectors.
Positive radicals are compared by squaring. The geometric arguments,
including persistence of the cells, are in the paper.

## Building the paper

Run from the directory containing main.tex with pdfLaTeX and the
packages in the preamble. The passes resolve the references.

    export SOURCE_DATE_EPOCH=1798329600
    pdflatex -interaction=nonstopmode -halt-on-error main.tex
    pdflatex -interaction=nonstopmode -halt-on-error main.tex
    pdflatex -interaction=nonstopmode -halt-on-error main.tex

## PDF check

Two clean builds with pdfTeX 1.40.29 (TeX Live 2026) and the epoch
above produced identical PDFs. The second and third passes in each
build were warning-free. The SHA-256 of the supplied main.pdf is

    03647ad4c179eedfbd96d5e6ed0bf16f90035cf6be93b4e211f2a0fdd4f2e65c
