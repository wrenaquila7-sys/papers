Ancillary files for "Szego's coefficient conjecture for p-fold symmetric univalent functions
holds exactly for p <= 8" (W. Aquila, December 2026).

Requirements: Python 3 (3.8 or later; tested with Python 3.14 and mpmath 1.3.0). certificate.py uses the standard library only.
constants.py also needs mpmath (interval arithmetic, mpmath.iv).
Run both with assertions enabled, that is, WITHOUT the option -O (both programs refuse to run
under -O). In certificate.py the certificate is the code from the line "from math import isqrt, comb"
to the end of the file.

certificate.py      python3 certificate.py > certificate.out
    Exact integer certificate for Lemma 13 of the paper (Section 7):
    (a) the rational test function nu is positive and strictly decreasing on [0,80];
    (b) the numerical facts 77 < (7/5)^13 < 80, H < 1.06 and 2(2.06/q - 1) < 77 used for
        1 < |phi(w)| < 77;
    (c) (P nu)(r) >= (226/125) nu(r) for 1 <= r <= (7/5)^13, where P is the operator (7.2);
    and the inequality 226^2500 > 125^2500 * 13^577 used at the end of the proof of Theorem 10.
    The interval 1 <= r^(1/13) <= 7/5 is divided into 512 equal intervals and 0 <= theta <= pi
    into 2048 equal intervals. On each box the integrand is bounded from below with integers,
    all roundings being made in the safe direction (see the comments at the top of the file).
    The program prints the certified lower bound for min (P nu)/nu in millionths, rounded down.
    Expected output (certificate.out):  1808399
    Every assert must pass. Running time: a few seconds.

constants.py        python3 constants.py > constants.out
    The small numerical inequalities used in the proofs, each named by the place where it is
    used (Lemmas 5 to 7, Corollary 9, the proof of Theorem 1, Corollaries 3 and 4,
    Section 7). Rational facts are checked exactly with fractions, the others with interval
    arithmetic at 60 digits. Each check is an assertion. Expected last line of constants.out:
    all checks passed

certificate.out, constants.out      the stored outputs of the two programs.
