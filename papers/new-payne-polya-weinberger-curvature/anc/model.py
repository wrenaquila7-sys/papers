"""Radial problems of Section 3: space forms and rank one symmetric spaces.

For each family of radial data (J, ell) and radius R the program solves the problems labelled
(radial) and (degone) in two independent ways and checks, at many interior points: the two
equations themselves, equation (geq), identity (modelid), conclusions (a), (b), (c) and (e) of
the lemma labelled lem:model, the relation m' = -ell (mprime), and, in the Euclidean case,
lambda R^2 = j_{n/2-1,1}^2 and lambda' R^2 = j_{n/2,1}^2.  For both families it checks the
ordering behind the lemmas labelled lem:second (space forms) and lem:ranksecond (rank one data):
the second radial eigenvalue exceeds lambda', and so does the lowest eigenvalue of degree two,
that is with the potential k(k+n-2)/sn^2 for k = 2 in a space form and, for the rank one data,
with the lower bound [k(n-d) + k(k+d-2)/cosh^2 r]/sinh^2 r of the proof of lem:ranksecond for
k = 2.  Monotonicity of both eigenvalues in R is checked on each family.
Separately: the elementary inequality from which the proof of lem:ranksecond obtains
(spheregap), namely
    [k(k+n-2) - (1 - cosh^-2 r) mu] / sinh^2 r >= ell(r)
for k >= 1 and every mu in [0, k(k+d-2)], with the identity used to rewrite the left side at
mu = k(k+d-2) and equality for k = 1 there, on a grid of r, k, mu and (n, d), d in {2, 4, 8},
n a multiple of d.

Channel 1 (mpmath, 34 digits).  The regular solution Phi_L of -(J Phi')' = L J Phi with
Phi_L(0) = 1 is G(z(r)) for a hypergeometric G: 0F1(; n/2; z) with z = -L r^2/4 (kappa = 0),
2F1(-nu, nu+n-1; n/2; z) with z = sin^2(r/2), L = nu(nu+n-1) (kappa = 1), and the Jacobi
function 2F1(a, b; n/2; z) with z = -sinh^2 r, a + b = (n+d-2)/2, ab = L/4 (kappa = -1 with
d = 1, and the rank one spaces).  Derivatives in z come from d/dz 2F1(a,b;c;z) =
(ab/c) 2F1(a+1,b+1;c+1;z) and its 0F1 analogue, never from the differential equations, so the
residual checks below test the closed forms.  lambda is the first zero of L -> Phi_L(R);
lambda' is the first zero of L -> Phi_L'(R)/L, and chi = -Phi_{lambda'}' is the eigenfunction
of (degone) (the device in the proof of lem:second, valid because m' = -ell; the check of the
(degone) residual confirms it).  A few derivatives are also taken numerically (mpmath.diff)
as a control on the formulas.
Channel 2 (numpy/scipy, double precision).  A second-order finite-difference scheme for the
radial, degree-one and degree-two problems built only from J, ell and the degree-two potentials
above, with Richardson
extrapolation; it supplies the ordered lowest eigenvalues and starts the root finder of
channel 1, which then converges to the same eigenvalue.
"""

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import mpmath as mp
import numpy as np
from scipy.linalg import eigh_tridiagonal

if not __debug__:
    raise SystemExit("Enable assertions")

mp.mp.dps = 34
TOL = mp.mpf(10) ** (-24)
FAIL = []
ORDER = []  # (family, second radial / lambda' - 1, lowest degree-two / lambda' - 1)


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL", msg, flush=True)
    return cond


class Data:
    """Space form (kappa in {0, 1, -1}) or rank one space (d in {2, 4, 8})."""

    def __init__(self, n, kappa=None, d=None):
        self.n = n
        if d is not None:
            self.kind, self.d, self.kappa = "rank", d, -1
            self.label = "rank one (n,d)=(%d,%d)" % (n, d)
        else:
            self.kind, self.kappa, self.d = "form", kappa, 1
            self.label = "space form kappa=%+d n=%d" % (kappa, n)

    # radial data, as printed in (formdata) and (rankdata) ------------------------------------
    def m(self, r):
        n, d = self.n, self.d
        if self.kappa == 0:
            return (n - 1) / r
        if self.kappa == 1:
            return (n - 1) * mp.cot(r)
        return (n - 1) * mp.coth(r) + (d - 1) * mp.tanh(r)

    def ell(self, r):
        n, d = self.n, self.d
        if self.kappa == 0:
            return (n - 1) / r ** 2
        if self.kappa == 1:
            return (n - 1) / mp.sin(r) ** 2
        return (n - d) / mp.sinh(r) ** 2 + (d - 1) / (mp.sinh(r) ** 2 * mp.cosh(r) ** 2)

    def J_np(self):
        n, d = self.n, self.d
        if self.kappa == 0:
            return lambda r: r ** (n - 1)
        if self.kappa == 1:
            return lambda r: np.sin(r) ** (n - 1)
        return lambda r: np.sinh(r) ** (n - 1) * np.cosh(r) ** (d - 1)

    def ell_np(self):
        n, d = self.n, self.d
        if self.kappa == 0:
            return lambda r: (n - 1) / r ** 2
        if self.kappa == 1:
            return lambda r: (n - 1) / np.sin(r) ** 2
        return lambda r: (n - d) / np.sinh(r) ** 2 + (d - 1) / (np.sinh(r) * np.cosh(r)) ** 2

    # closed forms ------------------------------------------------------------------------------
    def z(self, L, r):
        """z(r) and its first three r-derivatives."""
        if self.kappa == 0:
            return (-L * r * r / 4, -L * r / 2, -L / 2, mp.mpf(0))
        if self.kappa == 1:
            s, c = mp.sin(r), mp.cos(r)
            return (mp.sin(r / 2) ** 2, s / 2, c / 2, -s / 2)
        s2, c2 = mp.sinh(2 * r), mp.cosh(2 * r)
        return (-mp.sinh(r) ** 2, -s2, -2 * c2, -4 * s2)

    def params(self, L):
        n = self.n
        c = mp.mpf(n) / 2
        if self.kappa == 0:
            return None, None, c
        if self.kappa == 1:
            nu = (-(n - 1) + mp.sqrt((n - 1) ** 2 + 4 * L)) / 2
            return -nu, nu + n - 1, c
        rho = mp.mpf(n + self.d - 2) / 2
        s = mp.sqrt(mp.mpc(rho * rho - L))
        return (rho + s) / 2, (rho - s) / 2, c

    def G(self, L, k, z):
        """k-th z-derivative of the hypergeometric function, divided by its prefactor P_k
        (P_k = (a)_k (b)_k / (c)_k, or 1/(c)_k for 0F1); returns (value, P_k)."""
        a, b, c = self.params(L)
        if self.kappa == 0:
            return mp.hyp0f1(c + k, z), 1 / mp.rf(c, k)
        try:
            val = mp.hyp2f1(a + k, b + k, c + k, z)
        except ValueError:  # an exactly vanishing terminating series (integer nu on the sphere)
            val = mp.hyp2f1(a + k, b + k, c + k, z, zeroprec=8 * mp.mp.prec)
        pref = mp.rf(a, k) * mp.rf(b, k) / mp.rf(c, k)
        return val, pref

    def derivs(self, L, r, ks):
        z0, z1, z2, z3 = self.z(L, r)
        out = {}
        for k in ks:
            v, p = self.G(L, k, z0)
            out[k] = mp.re(v * p)
        return out, (z1, z2, z3)

    def phi(self, L, r):
        """Phi, Phi', Phi'' at r."""
        G, (z1, z2, z3) = self.derivs(L, r, (0, 1, 2))
        return G[0], G[1] * z1, G[2] * z1 ** 2 + G[1] * z2

    def chi(self, L, r):
        """chi = -Phi_L', chi', chi''."""
        G, (z1, z2, z3) = self.derivs(L, r, (1, 2, 3))
        return (-G[1] * z1, -(G[2] * z1 ** 2 + G[1] * z2),
                -(G[3] * z1 ** 3 + 3 * G[2] * z1 * z2 + G[1] * z3))

    def radial_condition(self, L, R):
        return mp.re(self.G(L, 0, self.z(L, R)[0])[0])

    def degone_condition(self, L, R):
        # Phi_L'(R) without the factor L that vanishes at L = 0
        return mp.re(self.G(L, 1, self.z(L, R)[0])[0])


def fd_eigs(data, R, degree, count, N):
    """lowest eigenvalues of -(J u')' + V J u = L J u on (0, R), u(R) = 0, by a cell-centred
    second-order finite-difference scheme in symmetric form, built from J and ell only.
    degree 0: V = 0; degree 1: V = ell; degree 2: V = 2n ell/(n-1) (space forms) or
    [2(n-d) + 2d/cosh^2 r]/sinh^2 r (rank one data, see the module docstring).  The problem is
    cut at r0 = R 10^(-10/n) with a no-flux condition: since J ~ r^(n-1) this moves the low
    eigenvalues by O(10^-10) relative and keeps the matrix well conditioned for large n."""
    n = data.n
    lf, Jn = data.ell_np(), data.J_np()
    r0 = R * 10 ** (-10.0 / n)
    h = (R - r0) / N
    rc = r0 + (np.arange(N) + 0.5) * h
    re = r0 + np.arange(N + 1) * h
    Jc, Je = Jn(rc), Jn(re)
    Je[0] = 0.0
    if degree == 0:
        V = np.zeros(N)
    elif degree == 1:
        V = lf(rc)
    elif data.kind == "form":
        V = 2 * n / (n - 1) * lf(rc)
    else:
        V = (2 * (n - data.d) + 2 * data.d / np.cosh(rc) ** 2) / np.sinh(rc) ** 2
    diag = (Je[1:] + Je[:-1]) / h ** 2 + V * Jc
    diag[-1] += Je[-1] / h ** 2  # Dirichlet: ghost value -u at R + h/2
    off = -Je[1:-1] / h ** 2
    return eigh_tridiagonal(diag / Jc, off / np.sqrt(Jc[1:] * Jc[:-1]), select="i",
                            select_range=(0, count - 1), eigvals_only=True)


def fd_richardson(data, R, degree, count):
    a = fd_eigs(data, R, degree, count, 4000)
    b = fd_eigs(data, R, degree, count, 8000)
    return (4 * b - a) / 3, np.abs(b - a)


def refine_root(f, x0):
    x0 = mp.mpf(x0)
    return mp.findroot(f, (x0 * (1 - mp.mpf("1e-6")), x0 * (1 + mp.mpf("1e-6"))), solver="secant",
                       tol=mp.mpf(10) ** (-(mp.mp.dps - 4)))


def run_case(data, R):
    n = data.n
    nfail = len(FAIL)
    tag = "%s R=%s" % (data.label, mp.nstr(R, 6))
    # channel 2, then channel 1 started from it
    e0, d0 = fd_richardson(data, float(R), 0, 2)
    e1, d1 = fd_richardson(data, float(R), 1, 1)
    lam = refine_root(lambda L: data.radial_condition(L, R), e0[0])
    lamp = refine_root(lambda L: data.degone_condition(L, R), e1[0])
    delta = lamp - lam
    check(abs(e0[0] - float(lam)) < 1e-9 * float(lam) + d0[0], tag + " radial eigenvalue: channels differ")
    check(abs(e1[0] - float(lamp)) < 1e-9 * float(lamp) + d1[0], tag + " degone eigenvalue: channels differ")
    check(e0[1] > float(lamp), tag + " second radial eigenvalue not above lambda'")
    e2, _ = fd_richardson(data, float(R), 2, 1)
    check(e2[0] > float(lamp), tag + " degree-two eigenvalue not above lambda'")
    ORDER.append((data.kind, e0[1] / float(lamp) - 1, e2[0] / float(lamp) - 1))
    fd_rel = max(abs(e0[0] / float(lam) - 1), abs(e1[0] / float(lamp) - 1))
    # ground states: phi and chi have no zero in (0, R)
    pts = [R * mp.mpf(i) / 30 for i in range(1, 30)]
    check(all(data.phi(lam, r)[0] > 0 for r in pts), tag + " phi has a zero in (0,R)")
    check(all(data.chi(lamp, r)[0] > 0 for r in pts), tag + " chi has a zero in (0,R)")
    # normalisation g(R) = 1: ratio of the derivatives at R
    s = data.chi(lamp, R)[1] / data.phi(lam, R)[1]
    worst = dict(radial=0, degone=0, geq=0, modelid=0, mprime=0, numdiff=0)
    rs = [R * mp.mpf(i) / 24 for i in range(1, 24)]
    rs += [R * (1 - mp.mpf(10) ** (-k)) for k in (2, 3, 4, 5, 6, 7)]
    rs += [R * mp.mpf(10) ** (-k) for k in (2, 3, 5)]
    rows = []
    for r in rs:
        p0, p1, p2 = data.phi(lam, r)
        c0, c1, c2 = data.chi(lamp, r)
        c0, c1, c2 = c0 / s, c1 / s, c2 / s
        mm, ll = data.m(r), data.ell(r)
        res = p2 + mm * p1 + lam * p0
        worst["radial"] = max(worst["radial"], abs(res) / (abs(p2) + abs(mm * p1) + abs(lam * p0)))
        res = c2 + mm * c1 - ll * c0 + lamp * c0
        worst["degone"] = max(worst["degone"],
                              abs(res) / (abs(c2) + abs(mm * c1) + abs(ll * c0) + abs(lamp * c0)))
        worst["mprime"] = max(worst["mprime"], abs(mp.diff(data.m, r) + ll) / ll)
        # g = chi/phi and the profiles of Section 3
        g0 = c0 / p0
        g1 = (c1 * p0 - c0 * p1) / p0 ** 2
        g2 = (c2 * p0 - c0 * p2) / p0 ** 2 - 2 * p1 * (c1 * p0 - c0 * p1) / p0 ** 3
        # g = chi/phi loses digits like (R - r) near R: the quotient-based residuals are scaled
        wgt = ((R - r) / R) ** 2
        terms = [g2, mm * g1, 2 * g1 * p1 / p0, -ll * g0, delta * g0]
        worst["geq"] = max(worst["geq"], wgt * abs(sum(terms)) / sum(abs(t) for t in terms))
        W, W1, W2 = 1 - g0 ** 2, -2 * g0 * g1, -2 * g1 ** 2 - 2 * g0 * g2
        q1 = p1 / p0
        q2 = p2 / p0 - q1 ** 2
        h = W * q1
        h1 = W1 * q1 + W * q2
        lhs = [lam * W, (W2 + mm * W1) / 2, h1, mm * h, h * h / W]
        rhs = [delta * g0 ** 2, -g1 ** 2, -ll * g0 ** 2]
        worst["modelid"] = max(worst["modelid"],
                               wgt * abs(sum(lhs) - sum(rhs)) / sum(abs(t) for t in lhs + rhs))
        rows.append(dict(r=r, g=g0, g1=g1, W=W, W1=W1, W2=W2, h=h, h1=h1, hh=h * h / W, e=W1 / 2 + h, p1=p1))
    # control on the derivative formulas: numerical derivatives at three points
    gfun = lambda r: data.chi(lamp, r)[0] / s / data.phi(lam, r)[0]
    Wfun = lambda r: 1 - gfun(r) ** 2
    hfun = lambda r: Wfun(r) * data.phi(lam, r)[1] / data.phi(lam, r)[0]
    for row in rows[3:20:7]:
        r = row["r"]
        worst["numdiff"] = max(worst["numdiff"],
                               abs(mp.diff(gfun, r) - row["g1"]) / (1 + abs(row["g1"])),
                               abs(mp.diff(Wfun, r, 2) - row["W2"]) / (1 + abs(row["W2"])),
                               abs(mp.diff(hfun, r) - row["h1"]) / (1 + abs(row["h1"])))
    for k, v in worst.items():
        check(v < (TOL if k != "numdiff" else mp.mpf(10) ** (-20)), tag + " residual %s = %s" % (k, mp.nstr(v, 3)))
    near = [row for row in rows if row["r"] > R * (1 - mp.mpf("0.0011"))]
    # lem:model (a): phi' < 0 on (0, R]
    check(all(row["p1"] < 0 for row in rows) and data.phi(lam, R)[1] < 0, tag + " (a) fails")
    # (b): g' > 0 and 0 < g < 1 on (0, R); g'(R) = 0, seen as g'(r)/(R - r) converging
    check(all(row["g1"] > 0 for row in rows), tag + " (b) g' > 0 fails")
    check(all(0 < row["g"] < 1 for row in rows), tag + " (b) 0 < g < 1 fails")
    # (e): W'/2 + h <= 0; W = O((R-r)^2), W' and h = O(R-r); W'', h', h^2/W have limits at R
    check(all(row["e"] <= 0 for row in rows), tag + " (e) W'/2 + h <= 0 fails")
    for key, power in (("g1", 1), ("W", 2), ("W1", 1), ("h", 1), ("W2", 0), ("h1", 0), ("hh", 0)):
        seq = [row[key] / (R - row["r"]) ** power for row in near]
        check(abs(seq[-1] - seq[-2]) < 1e-4 * (1 + abs(seq[-1])),
              tag + " (b)/(e) %s/(R-r)^%d has no limit at R" % (key, power))
    # (c): delta > ell(R)
    check(delta > data.ell(R), tag + " (c) fails")
    # special values
    if data.kappa == 0 and data.kind == "form":
        check(abs(lam * R ** 2 / mp.besseljzero(mp.mpf(n) / 2 - 1, 1) ** 2 - 1) < TOL, tag + " lambda R^2")
        check(abs(lamp * R ** 2 / mp.besseljzero(mp.mpf(n) / 2, 1) ** 2 - 1) < TOL, tag + " lambda' R^2")
    if data.kappa == 1 and abs(R - mp.pi / 2) < TOL:
        check(abs(lam - n) < TOL and abs(lamp - 2 * (n + 1)) < TOL, tag + " hemisphere values n, 2(n+1)")
    if data.kappa == -1:
        check(lam > (mp.mpf(n + data.d - 2) / 2) ** 2, tag + " lambda not above the bottom of the spectrum")
    if len(FAIL) == nfail:
        print("PASS %-34s lambda=%-15s lambda'=%-15s delta-ell(R)=%-9s resid %s fd %.0e"
              % (tag, mp.nstr(lam, 12), mp.nstr(lamp, 12), mp.nstr(delta - data.ell(R), 5),
                 mp.nstr(max(worst.values()), 1), fd_rel), flush=True)
    return lam, lamp


def spheregap():
    """the inequality of the proof of lem:ranksecond on harmonics of degree k >= 1"""
    nfail = len(FAIL)
    worst_id, worst_eq, margin, count = 0, 0, mp.inf, 0
    rs = [mp.mpf(x) for x in ("0.001", "0.01", "0.1", "0.3", "0.7", "1", "1.5", "2", "3", "5", "8", "15")]
    for d in (2, 4, 8):
        for n in range(d, 6 * d, d):
            for r in rs:
                s2, c2 = mp.sinh(r) ** 2, mp.cosh(r) ** 2
                ell = (n - d) / s2 + (d - 1) / (s2 * c2)
                for k in range(1, 16):
                    top = k * (k + d - 2)
                    for j in range(11):
                        mu = top * mp.mpf(j) / 10
                        lhs = (k * (k + n - 2) - (1 - 1 / c2) * mu) / s2
                        count += 1
                        if k == 1 and j == 10:  # mu = d - 1: equality (relative to the largest term)
                            worst_eq = max(worst_eq, abs(lhs - ell) * s2 / (n - 1))
                        else:
                            margin = min(margin, (lhs - ell) / ell)
                    # the rewriting of the left side at mu = k(k+d-2) in the proof
                    lhs = (k * (k + n - 2) - (1 - 1 / c2) * top) / s2
                    rhs = (k * (n - d) + k * (k + d - 2) / c2) / s2
                    worst_id = max(worst_id, abs(lhs - rhs) * s2 / (k * (k + n - 2)))
    check(margin > 0, "spheregap: inequality fails (relative margin %s)" % mp.nstr(margin, 3))
    check(worst_id < TOL and worst_eq < TOL, "spheregap: identity or equality at k = 1 fails")
    if len(FAIL) == nfail:
        print("PASS inequality behind (spheregap), lem:ranksecond: [k(k+n-2) - (1 - cosh^-2 r) mu]/sinh^2 r >= ell(r) "
              "at %d points (d = 2, 4, 8; n = d, ..., 5d; k = 1..15; 12 radii in [0.001, 15]; 11 values "
              "of mu in [0, k(k+d-2)]); equality at k = 1, mu = d - 1, elsewhere relative margin >= %s"
              % (count, mp.nstr(margin, 3)), flush=True)


def main():
    spheregap()
    cases = []
    for kappa, radii in ((0, ("0.5", "1", "2.5")), (-1, ("0.4", "1.2", "3")), (1, ("0.4", "1.1", "pi/2"))):
        for n in (2, 3, 5):
            cases.append((Data(n, kappa=kappa), radii))
    for n, d in ((4, 2), (6, 2), (8, 4), (16, 8)):
        cases.append((Data(n, d=d), ("0.4", "1.2", "3")))
    for data, radii in cases:
        lams = [run_case(data, mp.pi / 2 if R == "pi/2" else mp.mpf(R)) for R in radii]
        check(all(a[0] > b[0] and a[1] > b[1] for a, b in zip(lams, lams[1:])),
              data.label + " eigenvalues not decreasing in R")
    for kind, lemma in (("form", "lem:second"), ("rank", "lem:ranksecond")):
        rows = [o for o in ORDER if o[0] == kind]
        if check(rows and all(a > 0 and b > 0 for _, a, b in rows), lemma + ": ordering fails"):
            print("PASS %s ordering in %d cases: second radial eigenvalue / lambda' - 1 >= %.3f, lowest "
                  "degree-two eigenvalue / lambda' - 1 >= %.3f" % (lemma, len(rows), min(a for _, a, _ in rows),
                                                                  min(b for _, _, b in rows)), flush=True)
    if FAIL:
        raise SystemExit("model.py: %d FAILURES" % len(FAIL))
    print("PASS model.py", flush=True)


if __name__ == "__main__":
    main()
