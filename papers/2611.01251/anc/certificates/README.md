# Fixed-cap certificates for the least-cap manuscript

The supplement verifies prime-free models on the full continuous factor simplex. The JSON files are the free coefficients in the ordinary-row inversion. Reconstructing the two signed corrections and testing the resulting global bounds requires only these coefficients. Every printed PASS uses exact rational inequalities.

## Running the check

Use Python 3 with NumPy, a POSIX shell, and a C compiler with unsigned 128-bit integers such as GCC or Clang. Run the following from the extracted supplement directory.

```sh
sh run.sh data/thirtythree.json
```

With no arguments, `sh run.sh` checks every supplied table sequentially. The script compiles the included C source in this directory and sets the numerical libraries to one thread. On Linux, `(ulimit -v 2750000; nice -n 10 sh run.sh)` also applies the memory and scheduling settings used in the research runs. Each table runs in a separate Python process. Assertions must be enabled. A successful run exits with status zero. The reference transcripts give the exact rational upper bounds and positivity reserves.

## Input and algorithm

Divide every entry of `cuts` by `denominator` to obtain the bin edges. The first edge is the factor floor. The edge at zero-based position `small_bins` is the signed exponent, with default value one for the number of small bins. The last edge is one half. A key in `coefficients` gives the count in each successive bin. Unlisted free coefficients equal zero. A finite decimal denotes an exact rational. The profile named `23` adds a single observed-small correction with signs +1 at two rough factors and −1 at three. The scalar empty-row correction uses a box without a small part.

The interval scale in `intervals.py` is \(10^8\). The C transform computes each step convolution using enough finite-field moduli to exceed the product bound. It checks the reconstruction range before division by the mesh and the interval scale. The common transform order is at most \(2^{21}\). The direct integer oracle at startup checks both rounding directions. The lossless storage in `storage.py` compresses only the nonzero support.

The final loop in `verify.py` tests every free box carrying a constant or a possible tagged contribution and every possible set of observed factors left by those boxes. All other nonprime deviations vanish. Range queries for a tagged coordinate include both limiting traces. The displayed decimal approximations help compare runs; each pass compares the exact rational cap and lower reserve. The arithmetic lift and the strict-exponent statement are proved in the manuscript.


## Certificate families

The coefficient map in `data/` is sufficient to reproduce each continuum certificate. A table can specify several small bins. Every nonzero free coefficient then has the sum of its two least small lower edges at least equal to the signed level whenever it has two such coordinates. An observed pair below the level persists in every fragmentation, so it receives zero. For `empty_direction` equal to `aligned`, a common scalar varies the rough-only columns with the sign of their separated response. The verifier bounds their combined response before multiplying by the scalar. The outputs in `receipts/` give positivity and the rational cap separately.

The original coefficient tables and C source are under `original22/`. Independent tables, verifier, C transform and original transcripts are under `independent/`. With NumPy and SciPy installed, `sh independent/run.sh` rebuilds the independent C code, checks positivity and compares each final fraction with its original transcript. SciPy ranks candidate correction columns. The verifier tests the chosen columns and all final inequalities using interval arithmetic. At \(61/400\), the independent fraction rounds upwards to 3.4017432.

`python3 dirichlet_grid.py` checks the lower bounds for the specified uniform shifted-Dirichlet interpolations. `python3 grid_evidence.py` checks the four-type mass obstruction from the exact 72-grid extract in `grid72.json`. The extract includes the digests of its source arrays. `python3 one_observation.py` encloses the free-profile volume obstruction. These three scripts use the Python standard library.

The midpoint-strip floor check at \(1/36\) is in finite_floor.py, using the Buchstab majorant in the paper. The script dickman_tilt.py verifies twenty rational lattice instances of the tilted-mass comparison. Both use only the Python standard library.

The residual-permutation comparison for narrow divisor sets and the two one-sided lower bounds for the fixed-point correction are in [the subset estimate](subset_mask.md). The small exact permutation check is run with `python3 correction_count.py`.
