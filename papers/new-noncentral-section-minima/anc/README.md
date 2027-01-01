# Replaying the calculations

The article proves the results analytically. The scripts check algebra and
enclose the numbers in the table following Theorem 2.1. Neither script reads
external data or writes files.

From the directory containing `main.tex`, use Python with assertions enabled.
The checks were run with Python 3.14.4 and SymPy 1.14.0. Only the first
script needs SymPy. The second uses the Python 3.9+ standard library.

```sh
python3 -B anc/identities.py
python3 -B anc/switches.py
```

## Algebra

`identities.py` clears denominators in rational identities and expands
polynomials in exact arithmetic. A failed check raises an exception.
A successful run prints three confirmation lines, in order.

1. Section 2. The endpoint moments, the initial logarithmic derivative,
   the reduction of the stationary offset, its derivative, the degree-seven
   polynomial and the sign intervals for its coefficients.
2. Sections 3 to 5. The factorizations of the derivative of the weighted
   mean and the derivative at a hypothetical first zero, as well as the
   cone moments, height comparisons and simplex normalizations.
3. Appendix A. The polynomial recurrence including the last term, the
   differential equation and cubic factor, the derivative at zero and
   the chain rules at a joint zero.

The arguments for the domains of the variables, the signs and the numbers
of zeros are in the article.

## Numerical illustrations

For the two integer dimensions in the table set `p = n-1` and
`u = k*lambda`. Let M(j) be the integral of `y^j (1-u*y)^p` on [0,1]
and H(j) the integral of `y^j (1-y^2) (1-u*y)^(p-1)` there. With
`R = H(1)/H(0)`, the formulas in Section 2 give

```text
T^2 = M(0) R^2 / M(2)
3 F_lambda(T)^2 = 3 M(2) (1-u R)^(2p) / M(0)^3.
```

The second line is the squared ratio of the stationary height to the
cylinder height. The script uses binomial expansion and rational arithmetic.
It brackets the interior tie using the second line minus one, and the
return to the offset z0 using 27/64 minus the first line. In both cases
Theorem 2.1 gives a unique interior root. The initial interval [1/1000,1]
avoids the zero at the uniform law. The signs at its ends are checked.

After 68 bisections, monotonicity of the four positive integrals in u
gives bounds throughout each bracket. Square roots are enclosed with
integer square roots and outward rounding. The printed endpoints are
integers in units of 10^(-12). The end radius divided by the central
radius is 1-u at the tie. The relative drop is one minus the positive
square root of the second line at the return to z0.

```text
t0                   [649519052838, 649519052839] * 10^(-12)
dimension 6
end/central radius   [977401098924, 977401098925] * 10^(-12)
switch offset        [649488245542, 649488245543] * 10^(-12)
relative drop at t0  [000002356940, 000002356941] * 10^(-12)
dimension 10
end/central radius   [863916259818, 863916259819] * 10^(-12)
switch offset        [646366771163, 646366771164] * 10^(-12)
relative drop at t0  [002185466538, 002185466539] * 10^(-12)
```

Here `t0` in the output denotes z0 in the article.
