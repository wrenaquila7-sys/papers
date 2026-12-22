"""The radius R_n and the number mu_n of the proposition labelled prop:lat (section sec:lat).

For 0 < R < pi let lambda(R) be the first Dirichlet eigenvalue of the geodesic cap of radius R
in the unit sphere S^n and lambda'(R) its lowest eigenvalue of degree one, which is the second
eigenvalue of the cap (lemma lem:second, kappa = 1).  R_n is the zero in (pi/2, pi) of
    G(R) = lambda(pi - R) - lambda'(R),
and mu_n = lambda(R_n).  The text after the proposition quotes mu_n about 1.1388, 1.7157 and
2.2924 for n = 2, 3, 4, mu_n/n about 0.575 for n = 10 and 0.576 for n = 100, and, on S^3,
lambda(pi/3) = 8 = lambda'(pi/2) > lambda'(2 pi/3), so that mu_3 > 5/4.

Channel A (mpmath, 30 digits).  With L = nu(nu+n-1), lambda(R) and lambda'(R) come from the
first zero in nu > 0 of
    2F1(-nu, nu+n-1; n/2; sin^2(R/2))   and   2F1(1-nu, nu+n; n/2+1; sin^2(R/2)),
the regular solution of (radial) and its derivative, which solves (degone) because m' = -ell.
The zero is found by stepping nu up from 0 by at most 0.25, less than the spacing of
consecutive zeros, and refined by the Illinois method.
Channel B (numpy and scipy, double precision).  With x = cos r and f = sin^k r p(x) the
problem of degree k reads
    -(1 - x^2) p'' + (n + 2k) x p' = (L - k(k+n-1)) p,   p(cos R) = 0,
discretised by Chebyshev collocation on [cos R, 1] with 61 points.  The equation is collocated
at x = 1, which is the regularity condition at the centre of the cap, and the smallest
eigenvalue of the discrete problem is taken.  This channel uses neither hypergeometric
functions nor the derivative device of channel A.

Checks, for n = 2, 3, 4, 10 and 100:
  controls: the hemisphere gives lambda(pi/2) = n and lambda'(pi/2) = 2(n+1), so G(pi/2) =
  -(n+2); for n = 3, lambda(R) = pi^2/R^2 - 1 and lambda'(R) = m^2 - 1 with m the least root
  m > 1 of tan(mR) = m tan R;
  on the grid R = pi/2 + j pi/64, j = 0, ..., 16, of [pi/2, 3pi/4]: lambda(pi - R) increases
  and lambda'(R) decreases (channel A), G increases and changes sign once (both channels), and
  the two channels agree;
  R_n and mu_n in both channels, their agreement, the sign of G at R_n -+ 10^-3 and
  R_n -+ 10^-6, R_n in (pi/2, pi), 0 < mu_n < n, and the quoted values;
  for n = 3, R_3 from the closed forms alone, and the statement about R = 2pi/3;
  mu_n for n = 2, 3, 4 against the crossovers about 0.57, 0.80 and 1.02 quoted in the remark
  labelled rem:threshold for holes spread uniformly.
"""

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import mpmath as mp
import numpy as np
from scipy.linalg import eig
from scipy.optimize import brentq

if not __debug__:
    raise SystemExit("Enable assertions")

mp.mp.dps = 30
DIMS = (2, 3, 4, 10, 100)
GRID = [mp.pi / 2 + j * mp.pi / 64 for j in range(17)]
QUOTED = {2: ("1.1388", 4), 3: ("1.7157", 4), 4: ("2.2924", 4), 10: ("0.575", 3), 100: ("0.576", 3)}
UNIFORM = {2: "0.57", 3: "0.80", 4: "1.02"}
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL", msg, flush=True)
    return cond


def illinois(f, a, b, tol):
    fa, fb = f(a), f(b)
    assert fa * fb < 0
    side = 0
    while abs(b - a) > tol * (1 + abs(a)):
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


def first_zero(f, x, step, maxstep):
    """first zero of f to the right of x, where f(x) > 0, by steps of at most maxstep."""
    assert f(x) > 0
    while True:
        y = x + step
        fy = f(y)
        if fy <= 0:
            return y if fy == 0 else illinois(f, x, y, mp.mpf(10) ** (4 - mp.mp.dps))
        x, step = y, min(step * mp.mpf("1.25"), maxstep)


# ---------------------------------------------------------------------------- channel A
def hyp(a, b, c, z):
    try:
        return mp.hyp2f1(a, b, c, z)
    except ValueError:  # mpmath refuses an exactly vanishing terminating series
        return mp.hyp2f1(a, b, c, z, zeroprec=8 * mp.mp.prec)


def eig_A(n, k, R):
    """lambda(R) for k = 0 and lambda'(R) for k = 1, 30 digits."""
    z = mp.sin(mp.mpf(R) / 2) ** 2
    nu = first_zero(lambda t: hyp(k - t, t + n - 1 + k, mp.mpf(n) / 2 + k, z),
                    mp.mpf(0), mp.mpf("0.02"), mp.mpf("0.25"))
    return nu * (nu + n - 1)


def G_A(n, R):
    return eig_A(n, 0, mp.pi - R) - eig_A(n, 1, R)


# ---------------------------------------------------------------------------- channel B
M = 60
_j = np.arange(M + 1)
XI = np.cos(np.pi * _j / M)
_c = np.where((_j == 0) | (_j == M), 2.0, 1.0) * (-1.0) ** _j
D = np.outer(_c, 1 / _c) / (XI[:, None] - XI[None, :] + np.eye(M + 1))
D -= np.diag(D.sum(axis=1))


def eig_B(n, k, R):
    """the same eigenvalues by Chebyshev collocation, double precision."""
    a, b = (1 + np.cos(R)) / 2, (1 - np.cos(R)) / 2
    x = a + b * XI  # XI[0] = 1 is the centre of the cap, XI[M] = -1 its boundary
    D1 = D / b
    A = -np.diag(1 - x ** 2) @ D1 @ D1 + (n + 2 * k) * np.diag(x) @ D1
    B = np.eye(M + 1)
    A[M, :] = 0
    A[M, M] = 1  # Dirichlet condition p(cos R) = 0 in place of the equation
    B[M, M] = 0
    w = eig(A, B, right=False)
    w = w[np.isfinite(w)]
    w = w[np.abs(w.imag) < 1e-8 * (1 + np.abs(w))].real
    assert w.min() > -k * (k + n - 1)
    return w.min() + k * (k + n - 1)


def G_B(n, R):
    return eig_B(n, 0, np.pi - R) - eig_B(n, 1, R)


def rel(a, b):
    return abs(float(a) - float(b)) / max(1.0, abs(float(a)))


# ---------------------------------------------------------------------------- n = 3
def m3(R):
    """least root m > 1 of tan(mR) = m tan R, written sin(mR) cos R - m cos(mR) sin R = 0."""
    R = mp.mpf(R)
    return first_zero(lambda m: mp.sin(m * R) * mp.cos(R) - m * mp.cos(m * R) * mp.sin(R),
                      mp.mpf("1.01"), mp.mpf("0.05"), mp.mpf("0.05"))


def main():
    # controls
    errA = errB = 0
    for n in DIMS:
        for k, exact in ((0, n), (1, 2 * (n + 1))):
            errA = max(errA, abs(eig_A(n, k, mp.pi / 2) - exact))
            errB = max(errB, rel(exact, eig_B(n, k, np.pi / 2)))
    if check(errA < 1e-24 and errB < 1e-9, "hemisphere"):
        print("PASS hemisphere: lambda(pi/2) = n and lambda'(pi/2) = 2(n+1), so G(pi/2) = -(n+2),"
              " for n = 2, 3, 4, 10, 100 (channel A error %s, channel B relative error %.0e)"
              % (mp.nstr(errA, 1), errB), flush=True)
    errA = errB = 0
    for R in ("0.6", "1.7", "2.0", "2.4", "2.9"):
        R = mp.mpf(R)
        for k, exact in ((0, (mp.pi / R) ** 2 - 1), (1, m3(R) ** 2 - 1)):
            errA = max(errA, abs(eig_A(3, k, R) - exact) / exact)
            errB = max(errB, rel(exact, eig_B(3, k, float(R))))
    if check(errA < 1e-24 and errB < 1e-7, "n=3 closed forms"):
        print("PASS n=3: lambda(R) = pi^2/R^2 - 1 and lambda'(R) = m^2 - 1, m the least root > 1 of"
              " tan(mR) = m tan R, at R = 0.6, 1.7, 2.0, 2.4, 2.9 (relative error: channel A %s,"
              " channel B %.0e)" % (mp.nstr(errA, 1), errB), flush=True)

    # grid, R_n, mu_n and quoted values
    mu = {}
    for n in DIMS:
        a0 = [eig_A(n, 0, mp.pi - R) for R in GRID]
        a1 = [eig_A(n, 1, R) for R in GRID]
        gA = [x - y for x, y in zip(a0, a1)]
        b0 = [eig_B(n, 0, float(mp.pi - R)) for R in GRID]
        b1 = [eig_B(n, 1, float(R)) for R in GRID]
        gB = [x - y for x, y in zip(b0, b1)]
        agree = max(rel(x, y) for x, y in zip(a0 + a1, b0 + b1))
        mono = all(a0[i] < a0[i + 1] and a1[i] > a1[i + 1] for i in range(16))
        incr = all(g[i] < g[i + 1] for g in (gA, gB) for i in range(16))
        sA = [i for i in range(16) if gA[i] < 0 < gA[i + 1]]
        sB = [i for i in range(16) if gB[i] < 0 < gB[i + 1]]
        if not (sA and sB):
            raise SystemExit("latitude.py: n=%d: G does not change sign on the grid" % n)
        j = sA[0]
        if check(mono and incr and len(sA) == 1 and sA == sB and agree < 1e-8,
                 "n=%d: grid (monotone %s, G increasing %s, sign changes %s %s, agreement %.0e)"
                 % (n, mono, incr, sA, sB, agree)):
            print("PASS n=%d grid R = pi/2 + j pi/64, j = 0..16: lambda(pi - R) increases and lambda'(R)"
                  " decreases (channel A), G increases from %s to %s and changes sign once, between"
                  " j = %d and %d (both channels); channels agree to %.0e (relative)"
                  % (n, mp.nstr(gA[0], 6), mp.nstr(gA[-1], 6), j, j + 1, agree), flush=True)
        RA = illinois(lambda R: G_A(n, R), GRID[j], GRID[j + 1], mp.mpf(10) ** -22)
        RB = brentq(lambda R: G_B(n, R), float(GRID[sB[0]]), float(GRID[sB[0] + 1]), xtol=1e-15, rtol=1e-15)
        muA, muB = eig_A(n, 0, RA), eig_B(n, 0, RB)
        etaA = eig_A(n, 1, RA)
        dR, dmu = abs(RA - RB), rel(muA, muB)
        signs = all(G(n, R0 - d) < 0 < G(n, R0 + d)
                    for G, R0, d in ((G_A, RA, mp.mpf("1e-3")), (G_A, RA, mp.mpf("1e-6")),
                                     (G_B, RB, 1e-3), (G_B, RB, 1e-6)))
        q, digits = QUOTED[n]
        val = muA if n <= 4 else muA / n
        ok = [check(dR < 1e-9 and dmu < 1e-9 and abs(etaA - eig_A(n, 0, mp.pi - RA)) < 1e-18,
                    "n=%d: channels differ (R_n %.1e, mu_n %.1e)" % (n, dR, dmu)),
              check(signs, "n=%d: sign of G near R_n" % n),
              check(mp.pi / 2 < RA < mp.pi and 0 < muA < n, "n=%d: R_n or mu_n out of range" % n),
              check(abs(val - mp.mpf(q)) <= 5 * mp.mpf(10) ** -(digits + 1),
                    "n=%d: %s does not round to the quoted %s" % (n, mp.nstr(val, 8), q))]
        mu[n] = muA
        if all(ok):
            print("PASS n=%d: R_n = %s (%s pi), mu_n = %s, mu_n/n = %s, lambda'(R_n) = %s; channels agree"
                  " to %.0e (R_n) and %.0e (mu_n, relative); G < 0 at R_n - 1e-3, R_n - 1e-6 and G > 0 at"
                  " R_n + 1e-6, R_n + 1e-3 in both channels (text after prop:lat: %s about %s)"
                  % (n, mp.nstr(RA, 13), mp.nstr(RA / mp.pi, 7), mp.nstr(muA, 13), mp.nstr(muA / n, 7),
                  mp.nstr(etaA, 10), dR, dmu, "mu_n" if n <= 4 else "mu_n/n", q), flush=True)
        if n == 3:
            R3A = RA

    # n = 3 from the closed forms alone
    h = lambda R: (lambda m: mp.sin(m * R) * mp.cos(R) - m * mp.cos(m * R) * mp.sin(R))(mp.pi / (mp.pi - R))
    hs = [h(R) for R in GRID[:12]]  # pi/2 .. pi/2 + 11 pi/64 > 2 pi/3
    ch = [i for i in range(11) if hs[i] * hs[i + 1] < 0]
    if not ch:
        raise SystemExit("latitude.py: n=3: the closed-form equation for R_3 does not change sign")
    check(len(ch) == 1, "n=3: closed-form equation for R_3, sign changes %s" % ch)
    R3 = illinois(h, GRID[ch[0]], GRID[ch[0] + 1], mp.mpf(10) ** -26)
    least = abs(m3(R3) - mp.pi / (mp.pi - R3)) < 1e-20
    if check(least and abs(R3 - R3A) < 1e-18, "n=3: closed-form R_3 differs from channel A"):
        print("PASS n=3 from the closed forms: R_3 = %s solves tan(mR) = m tan R with m = pi/(pi - R),"
              " the least root > 1; |R_3 - R_3(channel A)| = %s; mu_3 = pi^2/R_3^2 - 1 = %s"
              % (mp.nstr(R3, 20), mp.nstr(abs(R3 - R3A), 1), mp.nstr((mp.pi / R3) ** 2 - 1, 20)), flush=True)
    R = 2 * mp.pi / 3
    lamL = eig_A(3, 0, mp.pi - R)
    lpA, lpB, lpC = eig_A(3, 1, R), eig_B(3, 1, float(R)), m3(R) ** 2 - 1
    lam = eig_A(3, 0, R)
    ok = (abs(lamL - 8) < 1e-24 and abs(eig_B(3, 0, float(mp.pi - R)) - 8) < 1e-9
          and abs(eig_A(3, 1, mp.pi / 2) - 8) < 1e-24 and lpA < 8 and lpB < 8 and lpC < 8
          and abs(lpA - lpC) < 1e-24 and abs(lam - mp.mpf(5) / 4) < 1e-24 and R3A < R and mu[3] > mp.mpf(5) / 4)
    if check(ok, "n=3, R = 2pi/3"):
        print("PASS n=3, R = 2pi/3: lambda(pi/3) = 8 = lambda'(pi/2) > lambda'(2pi/3) = %s (channel B %.10f,"
              " closed form %s), so G(2pi/3) > 0, R_3 < 2pi/3 and mu_3 > lambda(2pi/3) = 5/4 (text after prop:lat)"
              % (mp.nstr(lpA, 12), lpB, mp.nstr(lpC, 12)), flush=True)
    ok = all(mu[n] > mp.mpf(UNIFORM[n]) + mp.mpf("0.005") for n in UNIFORM)
    if check(ok, "mu_n against the uniform crossovers"):
        print("PASS mu_2, mu_3, mu_4 = %s exceed the crossovers about 0.57, 0.80, 1.02 for holes spread"
              " uniformly (remark rem:threshold)" % ", ".join(mp.nstr(mu[n], 5) for n in UNIFORM), flush=True)
    if FAIL:
        raise SystemExit("latitude.py: %d FAILURES" % len(FAIL))
    print("PASS latitude.py", flush=True)


if __name__ == "__main__":
    main()
