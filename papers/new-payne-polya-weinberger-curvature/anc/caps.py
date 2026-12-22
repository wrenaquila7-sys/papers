"""Geodesic caps of the unit sphere S^n (Sections 5 and 6, the remark labelled rem:threshold).

lambda(R) = lambda_1 of the cap of radius R and lambda'(R) = its lowest eigenvalue of degree one,
which is lambda_2 of the cap (lemma lem:second, kappa = 1).  With L = nu(nu+n-1),
    lambda(R):  first zero in nu of 2F1(-nu, nu+n-1; n/2; sin^2(R/2)),
    lambda'(R): first zero in nu of 2F1(1-nu, nu+n; n/2+1; sin^2(R/2))  (the derivative of the
                radial solution, which solves the degree-one problem because m' = -ell),
in 30-digit arithmetic, and independently by a finite-difference scheme in double precision.
Also the identity (frame) of Section 6 for the regular simplex.
Controls: the hemisphere gives n and 2(n+1); for n = 3, lambda(R) = (pi/R)^2 - 1 and
lambda'(R) = mu^2 - 1 with tan(mu R) = mu tan R.
rem:threshold: the program locates, for n = 2, ..., 6, the radius R* in (pi/2, pi) at which
lambda'(R) - n = lambda(R) (the difference changes sign once on a grid of (pi/2, pi)), and
prints lambda(R*) to 6 digits.  The remark quotes "about 0.57, 0.80 and 1.02" for n = 2, 3, 4;
these are checked to the two printed decimals.
"""

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import mpmath as mp
import numpy as np
from scipy.linalg import eigh_tridiagonal

if not __debug__:
    raise SystemExit("Enable assertions")

mp.mp.dps = 30
FAIL = []
QUOTED = {2: "0.57", 3: "0.80", 4: "1.02"}


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL", msg, flush=True)
    return cond


def hyp(a, b, c, z):
    try:
        return mp.hyp2f1(a, b, c, z)
    except ValueError:  # mpmath refuses an exactly vanishing terminating series
        return mp.hyp2f1(a, b, c, z, zeroprec=8 * mp.mp.prec)


def f_radial(n, nu, R):
    return hyp(-nu, nu + n - 1, mp.mpf(n) / 2, mp.sin(R / 2) ** 2)


def f_degone(n, nu, R):
    return hyp(1 - nu, nu + n, mp.mpf(n) / 2 + 1, mp.sin(R / 2) ** 2)


def first_nu(f, n, R):
    """first positive zero in nu (the function is positive at nu = 0)."""
    a = mp.mpf(0)
    fa = f(n, a, R)
    assert fa > 0
    step = mp.mpf("0.02")
    while True:
        b = a + step
        fb = f(n, b, R)
        if fb == 0:
            return b
        if fb < 0:
            return illinois(lambda x: f(n, x, R), a, b, mp.mpf(10) ** (-(mp.mp.dps - 4)))
        a, fa = b, fb
        step = min(step * mp.mpf("1.25"), mp.mpf("0.25"))


def illinois(f, a, b, tol):
    fa, fb = f(a), f(b)
    assert fa * fb < 0
    side = 0
    while abs(b - a) > tol:
        c = (a * fb - b * fa) / (fb - fa)
        fc = f(c)
        if fc == 0:
            return c
        if fc * fb > 0:
            b, fb = c, fc
            if side == -1:
                fa /= 2
            side = -1
        else:
            a, fa = c, fc
            if side == 1:
                fb /= 2
            side = 1
    return (a + b) / 2


def lam_of(n, nu):
    return nu * (nu + n - 1)


def cap(n, R):
    R = mp.mpf(R)
    return lam_of(n, first_nu(f_radial, n, R)), lam_of(n, first_nu(f_degone, n, R))


def fd(n, R, degree, N):
    """cell-centred finite differences for -(J u')' + V J u = L J u on (0, R), J = sin^(n-1),
    V = 0 or (n-1)/sin^2, cut at r0 = R 10^(-10/n) with a no-flux condition."""
    r0 = R * 10 ** (-10.0 / n)
    h = (R - r0) / N
    rc = r0 + (np.arange(N) + 0.5) * h
    re = r0 + np.arange(N + 1) * h
    Jc, Je = np.sin(rc) ** (n - 1), np.sin(re) ** (n - 1)
    Je[0] = 0.0
    V = np.zeros(N) if degree == 0 else (n - 1) / np.sin(rc) ** 2
    diag = (Je[1:] + Je[:-1]) / h ** 2 + V * Jc
    diag[-1] += Je[-1] / h ** 2
    off = -Je[1:-1] / h ** 2
    return eigh_tridiagonal(diag / Jc, off / np.sqrt(Jc[1:] * Jc[:-1]), select="i",
                            select_range=(0, 0), eigvals_only=True)[0]


def fd_rich(n, R, degree):
    a, b = fd(n, R, degree, 3000), fd(n, R, degree, 6000)
    return (4 * b - a) / 3, abs(b - a)


def simplex(n):
    """vertices of a regular simplex inscribed in S^n: the standard basis of R^(n+2), centred and
    normalised (they span a hyperplane of R^(n+2) identified with R^(n+1))."""
    P = []
    for j in range(n + 2):
        v = [-mp.mpf(1) / (n + 2)] * (n + 2)
        v[j] += 1
        nv = mp.sqrt(sum(x * x for x in v))
        P.append([x / nv for x in v])
    return P


def main():
    tol = mp.mpf(10) ** (-22)
    # Section 6, (frame): sum_j <a, p_j>^2 = (n+2)/(n+1) |a|^2 for a in the span, and the mutual
    # distances exceed pi/2 (inner products -1/(n+1))
    worst = 0
    for n in range(2, 9):
        P = simplex(n)
        for i in range(n + 2):
            for j in range(i + 1, n + 2):
                ip = sum(x * y for x, y in zip(P[i], P[j]))
                worst = max(worst, abs(ip + mp.mpf(1) / (n + 1)))
        for t in range(3):
            a = [mp.sin(7 * k + 3 * t + 1) for k in range(n + 2)]
            m = sum(a) / (n + 2)
            a = [x - m for x in a]  # in the span of the vertices
            lhs = sum(sum(x * y for x, y in zip(a, p)) ** 2 for p in P)
            worst = max(worst, abs(lhs - mp.mpf(n + 2) / (n + 1) * sum(x * x for x in a)))
    check(worst < tol, "simplex frame identity")
    print("PASS regular simplex in S^n, n = 2..8: (frame) identity and <p_i, p_j> = -1/(n+1)", flush=True)
    # controls
    for n in range(2, 9):
        l, lp = cap(n, mp.pi / 2)
        check(abs(l - n) < tol and abs(lp - 2 * (n + 1)) < tol, "hemisphere n=%d" % n)
    print("PASS hemisphere: lambda = n and lambda' = 2(n+1) for n = 2..8", flush=True)
    worst3 = 0
    for R in ("0.3", "0.9", "1.5", "2.2", "2.9", "3.1"):
        R = mp.mpf(R)
        l, lp = cap(3, R)
        worst3 = max(worst3, abs(l - ((mp.pi / R) ** 2 - 1)) / l)
        # tan(mu R) = mu tan R, mu the root that gives lp
        mu = mp.findroot(lambda x: mp.sin(x * R) * mp.cos(R) - x * mp.cos(x * R) * mp.sin(R),
                         mp.sqrt(lp + 1))
        worst3 = max(worst3, abs(lp - (mu ** 2 - 1)) / lp)
    check(worst3 < tol, "n=3 closed forms")
    print("PASS n=3: lambda(R) = (pi/R)^2 - 1 and lambda'(R) = mu^2 - 1, tan(mu R) = mu tan R"
          " (max rel. diff %s)" % mp.nstr(worst3, 2), flush=True)
    # the two eigenvalues as functions of the radius, both channels
    for n in (2, 3, 4):
        rows, prev = [], None
        worst = 0
        for k in (1, 2, 3, 4, 5, 6, 7, 8, 9, 95):
            R = mp.pi * k / (10 if k < 10 else 100)
            l, lp = cap(n, R)
            a, da = fd_rich(n, float(R), 0)
            b, db = fd_rich(n, float(R), 1)
            check(abs(a - float(l)) < 1e-9 * float(l) + da and abs(b - float(lp)) < 1e-9 * float(lp) + db,
                  "n=%d R=%s: channels differ" % (n, mp.nstr(R, 5)))
            worst = max(worst, abs(a / float(l) - 1), abs(b / float(lp) - 1))
            if prev:
                check(l < prev[0] and lp < prev[1], "n=%d: not decreasing in R" % n)
            check(lp > l, "n=%d: lambda' <= lambda" % n)
            prev = (l, lp)
            rows.append("%.2f:%s/%s" % (float(R / mp.pi), mp.nstr(l, 6), mp.nstr(lp, 6)))
        print("PASS n=%d cap (R/pi: lambda/lambda') %s; finite differences agree to %.0e"
              % (n, " ".join(rows), worst), flush=True)
    # rem:threshold: crossover lambda'(R) - n = lambda(R)
    for n in range(2, 7):
        F = lambda R: (lambda c: c[1] - n - c[0])(cap(n, R))
        grid = [mp.pi / 2 + (mp.pi / 2) * k / 20 for k in range(0, 20)] + [mp.pi * (1 - mp.mpf(10) ** (-k)) for k in (2, 3, 4)]
        vals = [F(R) for R in grid]
        changes = [i for i in range(len(vals) - 1) if vals[i] * vals[i + 1] < 0]
        check(len(changes) == 1 and vals[0] > 0 and vals[-1] < 0,
              "n=%d: lambda' - n - lambda does not change sign exactly once on (pi/2, pi)" % n)
        i = changes[0]
        Rs = illinois(F, grid[i], grid[i + 1], mp.mpf(10) ** (-22))
        l, lp = cap(n, Rs)
        check(grid[i] < Rs < grid[i + 1] and abs(lp - n - l) < mp.mpf(10) ** (-20),
              "n=%d: crossover root not converged" % n)
        a, _ = fd_rich(n, float(Rs), 0)
        b, _ = fd_rich(n, float(Rs), 1)
        check(abs((b - n - a)) < 1e-6, "n=%d: crossover not confirmed by finite differences" % n)
        msg = "n=%d: lambda'(R) - n - lambda(R) changes sign once, at R* = %s pi, where lambda_1(C) = %s" % (
            n, mp.nstr(Rs / mp.pi, 6), mp.nstr(l, 6))
        if n in QUOTED:
            ok = abs(l - mp.mpf(QUOTED[n])) <= mp.mpf("0.005")
            check(ok, "n=%d: crossover %s does not round to the quoted %s" % (n, mp.nstr(l, 6), QUOTED[n]))
            msg += " (remark: about %s)" % QUOTED[n]
        print("PASS " + msg, flush=True)
    if FAIL:
        raise SystemExit("caps.py: %d FAILURES" % len(FAIL))
    print("PASS caps.py", flush=True)


if __name__ == "__main__":
    main()
