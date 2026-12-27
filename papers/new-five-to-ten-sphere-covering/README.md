# The simplex bound for spherical coverings through dimension 39 and in large dimensions

Wren Aquila, December 2026, version 5

[Paper](main.pdf) | [LaTeX source](main.tex) | [Verification guide](anc/README.txt)

## Results

The sphere is $\mathbb S^{n-1}$ in $\mathbb R^n$. For a covering by
$m$ equal caps of radius $0<r<\pi/2$, write $s=\sin^2 r$ and
$K=n(1-s)$. The simplex bound of L. Fejes Toth is $m\ge\Psi_*(s)$.
Section 1 defines the regular simplex ratio $\Psi_*$.

* Theorem 1 and Theorem A prove the bound at every radius for
  $6\le n\le40$ and $n\ge n_0=10^{10^{11}}$. Equality occurs only for
  the regular simplex and the regular cross-polytope at their covering
  radii. The earlier results cited in Section 1 cover $3\le n\le5$.
* Theorem A also gives a quantitative local comparison for vertices
  anywhere in a cap when $n\ge n_0$ and $1/10\le K\le n/2$.
  Its constant is $10^{-25\,000\,000}$.
* For every $n\ge3$ the covering bound holds when $K\le6.0025$ or
  $K\ge4000$. It also holds for $m\le36.1286n$ at any radius.

The remaining question concerns only

$$
41\le n<10^{10^{11}},\qquad s>s_L(n),\qquad
6.0025<K<4000,\qquad m>36.1286n.
$$

The table in Theorem B starts at $s_L(41)=.620$ for these dimensions
and reaches $.820$ at $n=100000$. For the wider local intervals in
Theorem B(b) the Gram matrix must satisfy
$G-(K/n)\mathbf 1\mathbf 1^\top\succeq0$ on the whole space.
The supporting planes in the covering argument supply this condition.
Section 19 gives the joins and the deduction for coverings.

## Build the paper

Use pdfLaTeX with the AMS classes, T1 fonts, Latin Modern, amssymb,
booktabs, geometry and hyperref. The bibliography is in the source.
From the directory containing this file run

~~~
export TZ=UTC SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
~~~

## Check the certificates

[The ancillary guide](anc/README.txt) gives dependencies, commands
and expected outcomes for each certificate. It also describes the
negative tests for the finite extension and the angular checks.
Start in the directory containing this file. Leave Python assertions enabled.
The following checks file integrity, the coverage recorded for Lemma 30,
the input tables and several scalar computations.

~~~
cd anc
sha256sum -c SHA256SUMS
python3 -I -S -B extended/run.py audit
python3 -I -S -B extended/check_input.py
python3 -I -S -B checks/check_strips.py
~~~

For a fresh numerical verification of Sections 14 to 17 use the
following two commands from the same directory. The first uses the
Python standard library and takes several hours on one core. The second
also needs a C++17 compiler with the floating point arithmetic specified
in Section 17 and in the guide.

~~~
python3 -I -S -B extended/run.py all
python3 -I -S -B angular/run.py
~~~

The finite driver checks the union of the accepted bands, with five
specified refusals and the replacement bands. The angular driver checks
the small-radius extension and all three strips, including the endpoint
count. Both drivers test detection of failures. The ancillary guide also
gives the commands for Sections 8 and 9 and the supporting checks for
Sections 11 and 18. The proofs of the explicit onset and the comparison
for large $K$ are analytic.
