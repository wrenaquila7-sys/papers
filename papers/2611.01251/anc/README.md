# The least cap for removing primes below the square-root twisted level

This directory is the source supplement of the paper, the anc/ directory of its record. The main paper treats ordinary partner-multiple estimates through one half and twisted estimates through \(1/2-h\). It proves the exponent of the least pointwise cap for a prime-free flat sequence and for Goldbach's reflected, presieved baseline. Its continuum fixed-height examples and the conditional estimate for the genuine source use distinct hypotheses. The arithmetic lifting theorem cited by the paper is the companion manuscript in `model/`; compile it with `pdflatex model/prime_free_half_v4.tex`, run twice. [Arithmetic lifting theorem](model/prime_free_half_v4.tex)

## File names

The archive accepts only certain file types, so the C sources, the two shell scripts and the program transcripts carry an added `.txt`: `X.c.txt`, `X.sh.txt` and `X.out.txt` are the files `X.c`, `X.sh` and `X.out` named in the commands and notes below. `SHA256SUMS.txt` lists every other file of this directory under its name here. From this directory, check the files and restore the original names with the following commands.

```sh
sha256sum -c SHA256SUMS.txt
find . \( -name '*.c.txt' -o -name '*.sh.txt' -o -name '*.out.txt' \) -exec sh -c 'cp "$1" "${1%.txt}"' sh {} \;
```

## Reproduction

After restoring the names, run the following commands from this directory.

```sh
sh certificates/run.sh
sh certificates/independent/run.sh
python3 certificates/original22/stopped_circle22.py
python3 certificates/dirichlet_grid.py
python3 certificates/grid_evidence.py
python3 certificates/finite_floor.py
python3 certificates/dickman_tilt.py
python3 certificates/one_observation.py
python3 certificates/correction_count.py
python3 certificates/moment_response.py
```

The primary tables need Python 3, NumPy and a C compiler supporting unsigned 128-bit arithmetic. The independent implementation also uses SciPy. Each script runs its tables sequentially with numerical thread counts set to one. Preserve Python assertions. Select a single primary table with `sh certificates/run.sh data/thirteen.json` from this directory. The script interprets table paths from its own directory.

Each main-table receipt gives an exact rational upper and a strictly positive reserve. The finite floor, the open twisted endpoint of each such table, and the closed endpoints of the separate stopped-circle table appear in the paper. The three independent tables were fitted separately. The independent \(61/400\) upper ends in \(3.401743101166\ldots\), whose seven-decimal outward rounding is \(3.4017432\). [Certificate guide](certificates/README.md) · [Independent dyadic tables](certificates/independent/TABLES.md) · [Original sources](certificates/original22/README.md)

The comparison directory contains the spatial and maximum-conditioned arguments and the interval programs for the genuine Goldbach estimates cited in the paper. These require Python 3 and mpmath. The signed distribution hypothesis for the genuine source remains open. [Comparison notes](comparison/README.md)

## Verification and scope

The lifting model in this supplement is version 4.

The paper's strongest printed primary height is 3.952969 for every signed exponent strictly below 29/160. The separate interval implementation in the second_order directory tightens it to 3.9305823 with the same coefficients and floor. The original second-order receipt rounds upward to this value. With eight subdivisions in each final cell the included replay gives the still smaller exact bound \(8850799180902597/2251799813685248<3.9305445\). To reproduce it, install NumPy and python-flint and run the command below from this directory.

```sh
python3 certificates/second_order/recheck.py
```

All genuine Goldbach comparisons assume the centred signed hypothesis. The switched coefficient also requires an estimate for the ordinary distribution of products in the complementary range. The estimate is Proposition 5.2 of Lichtman, arXiv:2309.08522, with the factorization of its Proposition 6.1; its derivation is outside the scope of this supplement. [Conditional numerical comparison](comparison/README.md)

The smooth-test proof specifies the partner-multiple data. The squarefree localization proof treats unbounded weights above one half. [Smooth tests](certificates/smooth_divisors.md) · [Squarefree localization](certificates/squarefree_rows.md) · [Translated first moment](certificates/variation.md)
