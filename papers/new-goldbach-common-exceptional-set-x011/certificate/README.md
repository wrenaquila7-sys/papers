# Reproducing Appendix A

Run from the directory containing `main.tex`. A full run needs a C++20 compiler with GCC's signed 128-bit integers, builtins and overflow sanitizer, Bash, and Python 3 with the standard library. The recorded runs used GCC 15.2.0 and Python 3.14.4 on x86-64. Use the default Python mode with assertions enabled.

```bash
nice -n 10 bash certificate/verify.sh main
nice -n 10 bash certificate/verify.sh trial
```

Each command builds in a new temporary directory inside `certificate`, checks the volumes, adds the bounds as fractions and tests the margins. The runs are independent. The first suffices for the main theorem. The second checks the numerical premise of the earlier `trial_11087`. To repeat only the final rational calculation on the included logs, use

```bash
python3 -B certificate/sum.py 836 certificate/main.out
python3 -B certificate/sum.py 180 certificate/trial.out
```

The log header writes `code D/360000`. For **both** runs the cutoff is \(s=1/9-D/720000\). For **836** this gives \(2199/20000\). The chamber tests have zero tightening and use the two new right sides \(1+s\). For **180** the cutoff is \(3991/36000\) and the old tests have margin \(180/360000=1/2000\).

## Reading the calculation

* [price.hpp](price.hpp) gives the two target pairs, the two sets of strict tests, the recursion on disjoint subsets including the complement, and the projections. In a projection `k` is 5 and `K` is the original row. The code handles projected rows 7 and 8 in these runs. The common scaling of 1260 cancels in `charge`.
* [cells.hpp](cells.hpp) implements the ordered simplex, clipping by signs and coning over faces. [vol.hpp](vol.hpp) bounds the determinant ratio in units of \(2^{-68}\), before the factorial.
* [convex.cpp](convex.cpp) splits on the final sign, accumulates volume even when a score vanishes, and integrates using nonnegative upper interpolants. A line `VOL k t lo hi` encloses the whole chamber volume times \(2^{68}(k-1)!\), with `t` zero for direct rows. The `UP` line gives the scaled cost and its restoring factor. Intermediate counts are diagnostics.
* [sum.py](sum.py) checks both endpoints of each volume enclosure against an exact expression, checks completeness and relative widths, adds row 9 and computes the pair lower bound independently. Total upper bounds are rounded up only after adding the unrounded fractions. It also verifies the mesh, correlation and rounding inequalities.

This is an external numerical certificate. The logs do not check the analytic reduction. The chamber-volume comparison is a consistency check in addition to the subdivision proof.

