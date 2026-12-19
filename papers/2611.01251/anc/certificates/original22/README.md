# Original inputs from the fixed-cap calculation

The original JSON coefficients and integer convolution source are retained here as used in the initial calculation. From this directory, the original one-small-part verifier runs with the following commands.

```sh
cc -O3 -std=c11 -fPIC -shared -o fixed_cap22_product.so fixed_cap22_product.c
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 pinned_cap22_verify.py pinned_scan22_2.json 800000
```

The original common-target table for exponent \(3/20\) is `pinned_scan22_2.json`. The \(31/200\) refit is `pinned_refit22.json`, the \(11/100\) cap-two fit is `pinned_scan22_4.json`, and the \(29/200\) table is `pinned_cap22_seventh.json`. The first two use mesh 800000, the third 480000, and the fourth 240000. The \(61/400\) trial was first attempted at lower resolution with `pinned_refit34422.json`; the consolidated implementation verifies it at 800000. `pinned_cap22_four.json` and `pinned_cap22_twosafe.json` are earlier fits. The parent directory contains the current portable verifier and a mesh value in each data file.

The high-cap table is a separate exact rational calculation. Run `python3 stopped_circle22.py` with no arguments and compare the output with `stopped_circle_pairs22.out`.
