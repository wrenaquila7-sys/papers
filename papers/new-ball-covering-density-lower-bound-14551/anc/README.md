# Replaying the proof of the bound 1.45510009

This directory accompanies Wren Aquila, *A lower bound above 1.4551 for the density of ball coverings of three-space*. It contains the data, programs and expected records for the calculations in Sections 5–7. The geometry and the cited inputs from Lan Light are explained in the paper. [SOURCES.md](SOURCES.md) identifies the reused material and licences. No network access, other checkout, optimization software or third-party Python module is needed.

## Start here

Use a writable copy of `anc` on a 64-bit little-endian Linux system. The tested setup was x86-64, Python 3.14.4, GNU g++ 15.2.0 with C++20 and 128-bit integers, and the zlib development files. Allow about 100 MB for temporary files. The driver builds in a private directory under `anc`, runs the binaries locally and removes them on normal exit. Leave Python assertions enabled. The programs check rounding and use assertions and integer overflow traps. The exact compiler options are in `verify.py`.

For a full replay, run the following in `anc`.

```sh
sha256sum --check --quiet SHA256SUMS
python3 verify.py full --jobs 4
```

The first command is silent on success. The driver also verifies the manifest. Compilations are serial. The optional `--jobs` argument is the number of parallel local checks, from 1 to 4. It defaults to 1. For a shorter run choose one of the commands below.

```sh
python3 verify.py quick
python3 verify.py sample --jobs 3
```

| Mode | Calculations repeated | Indicative time |
| --- | --- | --- |
| `quick` | Scalar bounds, integer rings, both new mixed calculations and an audit of all stored local records | 28 s wall time |
| `sample` | All of `quick`, nine blocks covering all first-pass variants and all 34 retries | 145 s wall time with three workers |
| `full` | All of `quick`, all 172 blocks and all 34 retries | About 6,306 CPU seconds for the local work, plus compilation and the quick checks |

The CPU durations for the full calculation are the original measured times of 6,262 s on the first pass and 44 s on the retries. Budget roughly two hours for a serial run on a comparable idle CPU. With four workers the local stage can take around half an hour. Allow longer on a shared host. A sample run used a peak of about 374 MiB for the largest single process. Times and worker completion order depend on the machine.

## Expected output

All three commands print the following lines, interspersed with compilation notices.

```text
Inputs pass, 31 roots, 29762516 hint leaves
1.45510009440420030610 < density bound < 1.45510009440420030611
Record audit: 172 blocks, 54586332 calls, 34 deferred, 1284498 retry calls
MINIMUM 17280 / 1546188226560 SLOPE_DEGREE 5369741 / 1073741824
paired pass
MIXED PASS
```

The density bound in the second line is the constant in Theorem 1. The minimum is over 37 price nodes and three grades. The slope bounds the charges on wedges with two weak ends. The mixed programs test cases 0 and 1, then −1 and 2, at loss .018100. Their node counts appear in `expected.txt`.

In `sample` and `full`, each completed block prints a line such as `b00-00-02-0 pass`. The numbers specify first and last root, piece and mode, starting at zero. The successful retry line is

```text
END boxes 34 calls 1284498 failed 0 height 69
```

Expect exit status zero and exactly one of the following verdicts, followed by elapsed seconds.

```text
QUICK PASS (priced local calls checked by record only)
SAMPLE PASS (9 of 172 blocks recomputed, all 34 retries recomputed)
FULL PASS (55870830 priced local calls, zero unresolved boxes)
```

Only `full` repeats every local test. The other modes are useful for inspecting a build or checking the arithmetic and indexing.

## What is checked

1. `verify.py` checks the files and brackets the final constant using integer square roots and rational alternating series. It also checks the scalar inequalities needed in the estimates. The final prices are `data/charge.tab`, `data/charge.extra` and `data/charge.threshold`. Section 5.3 defines the format.
2. `ring.cpp` tests the complete turns with the final prices. `pair.cpp` and `partial.cpp` use a grid with denominator 2^40. See Sections 5.5, 6.1 and 6.3.
3. The driver reconstructs the upper table of Section 7.8 by increasing three base ordinates and checking its digest. In the local proof a success against this upper table also works for the final table. The block schedule partitions the leaves of each root in `data/shape.bin.gz`. These bits suggest subdivisions only. `local.cpp` and `src/` test the actual inequalities on the new budget, with denominator 2^42. The loss argument `18296` means .018296.
4. The audit checks the piece intervals, modes, leaf counts and deferrals against the schedule. There are 29,762,516 original leaves and 6,938,271 leaves in the zone requiring both tests. A successful test on a parent can cover many leaves. The first pass accounts for 36,700,787 leaf tests using 54,586,332 calls.
5. The 34 `OPEN` records give whole boxes, with root, depth, leaf number and twelve integer endpoints. The leaf number in the fourth field of each `OPEN` or `CLOSED` record counts from one within its root. Subtract one to obtain the zero-based index in the block formula of Section 7.8. For example, `OPEN 0 23 626032` refers to index 626031 in root 0. The retry uses these exact boxes and the final table. The audit matches each of them to a `CLOSED` record. Internal `failed kind` diagnostic lines and nonzero first-pass `failed` counts can occur before subdivision or retry. The final unresolved count must be zero.
6. For every computation requested, the driver compares the entire program output with its section of `expected.txt` after dropping CPU times. This includes diagnostic lines. The retry input comes from the audited records. In a full run the driver checks every corresponding first-pass output before starting the retry. A compilation error, failed assertion, trap or output difference stops the replay. A difference in a diagnostic or in traversal order on a different platform needs investigation before accepting a match.

## Two independent commands

```sh
python3 example.py
python3 upstream.py
```

The first reads the five-wedge example in Section 5 directly from the tables and takes under a second. Its last line is

```text
Five flagged wedges, numerators without and with the angle limit: -713805 23090
```

The second is optional. It reverses three edits to `partial.cpp`, checks the resulting file against the SHA-256 digest of Lan Light's original `mixed.cpp` from release v1.0.1 and runs the original angular tests and nine unpriced trees. These include the computational input to Light's Proposition A.1(2), cited in Section 6.3. This does not replay Light's priced certificate. Expect about 98 s wall time and the following lines among the output.

```text
Lan Light v1.0.1 mixed.cpp digest matches
MIXED PASS
UPSTREAM PASS (nine unpriced trees, 9982179 nodes)
```
