# Optional checks and replay

Every proof in the article is analytic. These six programs check identities on finite examples and test numerical implementations of the comparisons. They carry no part of the proof and give no threshold for the theorems.

Use a POSIX shell, Python 3.10 or newer and mpmath. The archived output was produced with CPython 3.14.4 and mpmath 1.3.0 on Linux. No input files, network access or random seed arguments are needed. Keep Python assertions enabled. From this directory run

```sh
sh replay.sh > actual.txt
diff -u expected.txt actual.txt
```

The script stops if an assertion fails. A successful run on the reference environment exits with status zero and produces an empty diff. Numerical output may vary in its last digits with the platform. The programs can also be run individually, for example with `python3 -B check4.py`.

The EXACT checks use integers or rational arithmetic. In particular, check.py compares the moments of a sum of fair signs as fractions with denominator 2^j before reduction, and check2.py sums the Hermite moment products as integers. The FLOAT checks, including the interval and grid summaries preceding the 200-digit result, involve ordinary or multiprecision floating point. These are consistency tests. Increasing the precision does not turn them into certificates.

| File | What is checked |
|---|---|
| check.py | Sign cubes with ties, the largest-distance index, a second smoothing, binomial score ratios, moments and the capped Fourier test. |
| check2.py | Projection and pair estimates, cumulative probabilities and row means, the binomial expansion and curvature. The initial Gaussian polynomial moments are an auxiliary check. |
| check3.py | Fourier signs and normalization, multiple small factors, cyclic differences, band limits, dyadic estimates and sign flips. |
| check4.py | Conditional and total entropies, quadratic subtraction, longer zero row and relative entropy identities for 36 systems. Breakpoints and runs encode fine meshes up to denominator 10^90. The interval cases use piecewise constant densities. |
| check5.py | Binomial second derivative, moving part of a coin, and sign cubes for smoothed rounding. |
| check6.py | Three obstructions, two exceptional rows, averaging over cuts, short-grid refinement, the derivative in Section 10.2 compared with direct convolution, and systems with a uniform input. |

## Sources for the extra examples

In check6.py the reversed four-symbol pair is from the [last example of Gao](https://github.com/Leo66Gao/solved-conjectures/tree/7886ca2e03027d435398f12ac7426ca11678d6e7/13-entropy-of-sums). The equal-probability row, fourth difference, two exceptional rows and short-grid refinement refer respectively to Example 1, the discussion after Proposition 8.3, equation (20) and the discussion after Proposition 8.2 of [LH-03 v1.2](https://github.com/LH-03/bounded-sum-entropy/blob/1df679364b8c0518f51757f40a5609bdcf116245/paper.md). The four-symbol reflection example shows that the operation can decrease entropy. It is a single example, with no general assertion about the sign. The checks outside the main argument are included so all six test sets can be replayed together.
