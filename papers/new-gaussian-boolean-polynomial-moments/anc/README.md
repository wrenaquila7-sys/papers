# Replaying the finite bounds

The computational parts of *Sharp Gaussian and Boolean polynomial moments* are the certificate in Appendix A and the angular comparisons in the proof of Proposition 7. The general bound for \(2<p<3\) from degree \(3000/(p-2)\) and the proof of eventual parity use no computer estimates.

## Running the certificate

Use Python 3 with python-flint 0.9.0. The reference run used CPython 3.14.4 on 64-bit Linux, with FLINT 3.6.0. The script uses one thread and 88-bit Arb precision, has no data files, and does not access the network. From the directory containing this guide, with the dependency already installed, run

~~~sh
python3 -u check.py
~~~

If a separate environment is needed, the following commands create one in a temporary directory and install the dependency from PyPI. The installation step needs network access.

~~~sh
work=$(mktemp -d)
python3 -m venv "$work/venv"
"$work/venv/bin/python" -m pip install "python-flint==0.9.0"
"$work/venv/bin/python" -u check.py
~~~

The reference run took about 128 seconds and used less than 30 MiB. The final exponent takes most of the time. Success means exit status zero with the last line

~~~text
all checks passed
~~~

The script raises an exception on an uncovered interval or a failed comparison. A printed ball is a diagnostic rounded for display. Every acceptance decision is made before printing. The tests do not depend on Python assertions.

## What to compare

* The function `angular()` checks the five upper bounds on \(\rho\) in Section 3.1 and the lower bound at six.
* The function `profiles()` implements Appendix A.1. The integer recurrence evaluates each Hermite polynomial exactly before normalization. Rows 0 and 1 enclose the normalized squared norm for a single level from below and above. Rows 2 and 3 do the same for the parity class. The pointwise lower and upper endpoints in the mixture calculations are used in the monotone direction before taking powers. This handles nodes close to zeros.
* For orders 2 through 13, `low()` and `split()` partition each interval recursively. `covers()` checks the two-level inequality for the parity class, then tries (A.2) and, when needed, (A.3). The two counts on each line correspond to the rows H and V in Appendix A.2. The reference run uses 131 sets of small-order bounds.
* For orders 14 through 217, `high()` checks both classes on eleven intervals, including the unbounded last interval. The printed numbers bound the left side of (A.2) divided by the lower bound at the right endpoint. All are below 0.993. The parity check for (3.6) is separate.
* For the six exponents in Appendix A.3, `samples()` propagates the unpenalized upper bound one degree at a time from degree one. It checks both the strict bounds needed at every claimed degree through the cutoff and the rounded upper bounds in the table. It also checks the analytic estimate at the first index where that estimate covers all remaining degrees.

The mathematical reduction to these comparisons, the midpoint error and the infinite tails are proved in the paper. A successful replay verifies only the finite inequalities. The paper can be typeset directly with pdfLaTeX, without running the certificate.
