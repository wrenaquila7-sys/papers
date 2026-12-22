"""The sphere S^2 with four holes (Section 6 and the remark labelled rem:threshold).

Omega_eps is S^2 minus the closed geodesic discs of radius eps about the vertices p_0, ..., p_3
of a regular tetrahedron (the sets Omega_eps of Section 6 for n = 2), and C is the cap with
lambda_1(C) = lambda_1(Omega_eps), that is S^2 minus one closed disc of radius beta.  The
remark reports a change of sign of lambda_2(Omega_eps) - lambda_2(C) near eps = 0.00985, where
lambda_1(Omega_eps) is about 0.5045, with positive values just below this radius.

Multipole method (mpmath, 20 digits, more near the holes).  With lambda = nu(nu+1) and polar
coordinates (theta, phi) about a point p, the functions F_m(theta) cos(m phi), where
    F_m(theta) = P_nu^{-m}(-cos theta) = cot(theta/2)^m 2F1(-nu, nu+1; 1+m; cos^2(theta/2)) / m!,
solve Delta u + lambda u = 0 on S^2 minus {p}.  Finite sums of them about the four centres
solve the equation exactly on Omega_eps, and lambda is an eigenvalue of the truncated problem
when such a sum has vanishing Fourier coefficients, up to the truncation order, on the boundary
circles: det A(lambda) = 0.  Two symmetry-reduced systems are used.
  A1:  functions invariant under the symmetry group T_d of the tetrahedron,
       sum_k a_k sum_j F_3k(theta_j) cos(3k phi_j), k <= K; conditions on circle 0.
  C3v: functions invariant under the stabiliser of p_0, sum_k a_k F_3k(theta_0) cos(3k phi_0)
       + sum_m b_m sum_{j=1,2,3} F_m(theta_j) cos(m phi_j), m <= M; conditions on circles 0
       and 1 (circles 2 and 3 follow by symmetry).
The polar frame at p_0 points to p_1 and the frames at p_1, p_2, p_3 point to p_0, which gives
the sums the stated invariance.  The truncation is (K, M) = (2, 6).  The Fourier coefficients
of the terms about the other centres come from the trapezoid rule (2K + 8 and 2M + 8 intervals
on half periods), those of the term about the circle's own centre are exact.  At nu = 1 the
basis is linearly dependent (sum_j P_1(-cos theta_j) = 0, and P_1(-cos theta_0) and the C3v sum
of the m = 1 terms are both multiples of <x, p_0>), so the determinants vanish at lambda = 2 to
the orders 1 (A1) and 2 (C3v); they are divided by (lambda - 2)^order.  The columns carry fixed
positive factors, independent of lambda, close to 1/|F_m(eps)|.

Identification.  The eigenvalues of S^2 are 0, 2, 2, 2, 6, ..., so lambda_5(Omega_eps) >= 6 by
domain monotonicity.  Take the zeros found as eigenvalues of Omega_eps, to the accuracy shown by
the checks below.  A zero t of the C3v system whose eigenfunction is not of A1 type generates
the three-dimensional representation T2 of T_d, so t has multiplicity at least three.  With a
zero a of the A1 system, if a < 6 and t < 6 these are four eigenvalues below 6 counted with
multiplicity, hence lambda_1, ..., lambda_4, and since lambda_1 is simple,
lambda_1 = a < t = lambda_2 = lambda_3 = lambda_4.  The T2 type is checked: the sum of the
eigenfunction over the four rotations diag(+-1, +-1, +-1) of determinant one, which lie in T_d,
vanishes, while for the A1 type it is four times the function.

Comparison cap (one-dimensional, exact).  beta is the zero in (0, pi/2) of theta -> F_0(theta)
at nu = nu(lambda_1).  By the lemma labelled lem:second (kappa = 1, radius pi - beta),
lambda_2(C) is the lowest degree-one eigenvalue, the zero in (2, 6) of lambda -> F_1(beta).

Checks.  The basis functions solve Legendre's equation (numerical derivatives), and the order
recurrence used below agrees with the formula.  For a single hole the multipole system is
diagonal with entries F_m(beta); its zeros for m = 0, 1 are compared with a finite-difference
discretisation of the radial problems built only from J = sin r and the potentials k^2/sin^2 r,
which also shows that the second radial eigenvalue and the lowest degree-two eigenvalue of the
cap exceed lambda_2(C).  This is done for three larger holes and for the cap C of every case.
For every eps: the zeros move by less than 10^-12 when the truncation is raised to (3, 9); the
C3v system also vanishes at lambda_1; both eigenfunctions vanish on all four circles at points
off the quadrature nodes, to 10^-8 of their largest value at sample points; the T2 test above.
Then the sign of lambda_2(Omega_eps) - lambda_2(C): negative at eps = 0.2, 0.1, 0.02 and
0.0099, positive at eps = 0.0098, 0.005, 0.001, 10^-4 and 10^-8; one secant step in log eps for
the crossover, and lambda_1 there.  Last, lambda_1(Omega_0.25) > 2, so that for eps >= 0.25 the
theorem labelled thm:sphere gives lambda_2(Omega_eps) <= lambda_2(C), since lambda_1 increases
with eps.
"""

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import mpmath as mp
import numpy as np
from scipy.linalg import eigh_tridiagonal

if not __debug__:
    raise SystemExit("Enable assertions")

mp.mp.dps = 20
ROOT_TOL = mp.mpf(10) ** (-15)
LOW, HIGH = (2, 6), (3, 9)  # truncations (K, M)
CASES = (("0.2", -1), ("0.1", -1), ("0.02", -1), ("0.0099", -1),
         ("0.0098", 1), ("0.005", 1), ("0.001", 1), ("0.0001", 1), ("1e-8", 1))
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL", msg, flush=True)
    return cond


# ---------------------------------------------------------------- basis functions and geometry
def nu_of(lam):
    return (-1 + mp.sqrt(1 + 4 * mp.mpf(lam))) / 2


def F(m, nu, theta):
    """P_nu^{-m}(-cos theta): regular at theta = pi, singular at theta = 0.  For small theta the
    argument cos^2(theta/2) is close to 1 and its distance from 1, about theta^2/4, would lose
    digits, so the working precision is raised by 2 log10(2/theta) digits."""
    extra = int(mp.ceil(2 * mp.log10(2 / theta))) if theta < 2 else 0
    with mp.extradps(extra):
        c = mp.cos(theta / 2)
        val = (c / mp.sin(theta / 2)) ** m * mp.hyp2f1(-nu, nu + 1, 1 + m, c * c) / mp.factorial(m)
    return +val


def F_orders(mmax, nu, theta):
    """[F_0, ..., F_mmax] at theta, from two values of the formula above and the recurrence
    F_(m-2) + 2(m-1) cot(theta) F_(m-1) + (nu+m)(nu+1-m) F_m = 0 (DLMF 14.10.1).  For large m the
    ratio F_(m-1)/F_m is about m tan(theta/2) for this solution and about -m cot(theta/2) for a
    second one.  So the recurrence is run downwards from F_mmax and F_(mmax-1) if theta > pi/2,
    and upwards from F_0 and F_1 if theta <= pi/2; in both cases it is stable."""
    if mmax <= 1:
        return [F(m, nu, theta) for m in range(mmax + 1)]
    ct = mp.cot(theta)
    if theta > mp.pi / 2:
        out = [F(mmax - 1, nu, theta), F(mmax, nu, theta)]
        for m in range(mmax, 1, -1):
            out.insert(0, -2 * (m - 1) * ct * out[0] - (nu + m) * (nu + 1 - m) * out[1])
    else:
        out = [F(0, nu, theta), F(1, nu, theta)]
        for m in range(2, mmax + 1):
            out.append(-(out[m - 2] + 2 * (m - 1) * ct * out[m - 1]) / ((nu + m) * (nu + 1 - m)))
    return out


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def frame(p, toward):
    """(p, e1, e2) with e1 the unit tangent at p pointing to `toward` and e2 = p x e1."""
    d = dot(toward, p)
    e1 = [t - d * x for t, x in zip(toward, p)]
    s = mp.sqrt(dot(e1, e1))
    e1 = [x / s for x in e1]
    e2 = [p[1] * e1[2] - p[2] * e1[1], p[2] * e1[0] - p[0] * e1[2], p[0] * e1[1] - p[1] * e1[0]]
    return p, e1, e2


def polar(x, fr):
    """polar angle and azimuth of the unit vector x in the frame fr (accurate for small angles)."""
    p, e1, e2 = fr
    a, b = dot(x, e1), dot(x, e2)
    return mp.atan2(mp.sqrt(a * a + b * b), dot(x, p)), mp.atan2(b, a)


def on_circle(fr, eps, t):
    p, e1, e2 = fr
    ce, se, ct, st = mp.cos(eps), mp.sin(eps), mp.cos(t), mp.sin(t)
    return [ce * a + se * (ct * b + st * c) for a, b, c in zip(p, e1, e2)]


S3 = 1 / mp.sqrt(3)
P = [[S3, S3, S3], [S3, -S3, -S3], [-S3, S3, -S3], [-S3, -S3, S3]]
FR = [frame(P[0], P[1])] + [frame(P[j], P[0]) for j in (1, 2, 3)]
V4 = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]  # rotations in T_d taking p_0 to p_j


def column_factor(m, eps):
    """positive, independent of lambda, comparable to 1/|F_m(eps)| for 0 < lambda < 6."""
    if m == 0:
        return mp.mpf(1)
    r = mp.mpf(3) / 2
    return (eps / 2) ** m * mp.gamma(1 + m + r) * abs(mp.gamma(m - r)) / mp.gamma(m)


# ---------------------------------------------------------------- the two symmetry-reduced systems
class Holes:
    def __init__(self, eps, K, M, kind):
        assert kind in ("A1", "C3v")
        self.eps, self.kind = mp.mpf(eps), kind
        # columns (order m, centres of the sum) and the highest order needed about each centre
        if kind == "A1":
            self.cols = [(3 * k, (0, 1, 2, 3)) for k in range(K + 1)]
            self.mmax = [3 * K] * 4
        else:
            self.cols = [(3 * k, (0,)) for k in range(K + 1)] + [(m, (1, 2, 3)) for m in range(M + 1)]
            self.mmax = [3 * K, M, M, M]
        self.scale = [column_factor(m, self.eps) for m, _ in self.cols]
        self.order = 1 if kind == "A1" else 2  # of the zero at lambda = 2
        # rows: Fourier coefficients cos(3k t) on circle 0 and cos(m t) on circle 1 (C3v only), by
        # the trapezoid rule over [0, pi/3] and [0, pi], where the restrictions are even and
        # 2pi/3-periodic, resp. even, in t.  Stored: the lambda-independent data of every node.
        circles = [(0, K + 1, mp.pi / 3, 2 * K + 8)]
        if kind == "C3v":
            circles.append((1, M + 1, mp.pi, 2 * M + 8))
        self.rows = []
        for circle, count, length, nq in circles:
            first = 0 if circle == 0 else K + 1
            ids = list(range(first, first + count))  # rows of this circle, and their own columns
            nodes = []
            for i in range(nq + 1):
                t, w = i * length / nq, length / nq / (2 if i in (0, nq) else 1)
                x = on_circle(FR[circle], self.eps, t)
                nodes.append(([w * mp.cos(self.cols[r][0] * t) for r in ids], self.geometry(x, own=circle)))
            self.rows.append((nodes, ids, circle, length))

    def geometry(self, x, own=None):
        """theta_j and cos(m phi_j), m <= mmax_j, about the centres j other than `own`."""
        out = {}
        for j, f in enumerate(FR):
            if j != own:
                th, ph = polar(x, f)
                out[j] = (th, [mp.cos(m * ph) for m in range(self.mmax[j] + 1)])
        return out

    def values(self, nu, geo):
        """values of the basis functions at a point with data `geo`."""
        Fs = {j: F_orders(self.mmax[j], nu, th) for j, (th, _) in geo.items()}
        return [sum(Fs[j][m] * geo[j][1][m] for j in js if j in geo) for m, js in self.cols]

    def matrix(self, lam):
        nu = nu_of(lam)
        n = len(self.cols)
        A = [[mp.mpf(0)] * n for _ in range(n)]
        for nodes, ids, circle, length in self.rows:
            vals = [self.values(nu, geo) for _, geo in nodes]
            for i, r in enumerate(ids):
                weights = [w[i] for w, _ in nodes]
                for col in range(n):
                    A[r][col] = mp.fdot(weights, [v[col] for v in vals])
            Fown = F_orders(self.mmax[circle], nu, self.eps)  # the exact own-centre terms
            for r in ids:
                m = self.cols[r][0]
                A[r][r] += Fown[m] * (length if m == 0 else length / 2)
        return mp.matrix([[A[r][col] * self.scale[col] for col in range(n)] for r in range(n)])

    def det(self, lam):
        return mp.det(self.matrix(lam)) / (lam - 2) ** self.order

    def eigenfunction(self, lam):
        """the function given by a null vector of the matrix at an eigenvalue."""
        U, S, V = mp.svd_r(self.matrix(lam))
        k = min(range(len(S)), key=lambda i: S[i])  # the smallest singular value
        coef = [V[k, i] * self.scale[i] for i in range(V.cols)]
        nu = nu_of(lam)
        return lambda x: sum(c * v for c, v in zip(coef, self.values(nu, self.geometry(x))))


# ---------------------------------------------------------------- roots
def illinois(f, a, b, fa=None, fb=None, tol=ROOT_TOL):
    fa = f(a) if fa is None else fa
    fb = f(b) if fb is None else fb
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


def sign_changes(f, grid):
    v = [f(x) for x in grid]
    return [(grid[i], grid[i + 1]) for i in range(len(grid) - 1) if v[i] * v[i + 1] < 0]


def refine(f, x):
    """the zero of f near x, for a truncation close to the one that gave x: a sign change on
    x (1 -+ 10^-12) and one secant step."""
    rel = mp.mpf(10) ** (-12)
    a, b = x * (1 - rel), x * (1 + rel)
    fa, fb = f(a), f(b)
    if not check(fa * fb < 0, "no zero within 10^-12 of %s at the higher truncation" % mp.nstr(x, 15)):
        raise SystemExit("holes.py: truncation check failed")
    return (a * fb - b * fa) / (fb - fa)


GRID_A1 = [mp.mpf(10) ** (-2 + mp.mpf(i) / 6) for i in range(14)]  # 0.01 ... 1.47
GRID_A1 += [mp.mpf(x) for x in ("1.9", "2.5", "3.5", "4.5", "5.9")]
GRID_C3 = [2 + mp.mpf(x) for x in ("0.03", "0.1", "0.25", "0.6", "1.5", "3.9")]


# ---------------------------------------------------------------- Omega_eps
def lambda_12(eps, brackets=None):
    """lambda_1 and lambda_2 of Omega_eps with the checks described above; `brackets` are
    intervals for the two zeros, otherwise found by scanning (0.01, 5.9) and (2.03, 5.9)."""
    tag = "eps=%s" % mp.nstr(eps, 6)
    A, C = Holes(eps, *LOW, "A1"), Holes(eps, *LOW, "C3v")
    if brackets is None:
        za, zc = sign_changes(A.det, GRID_A1), sign_changes(C.det, GRID_C3)
        if not check(len(za) == 1 and len(zc) == 1,
                     tag + ": expected one A1 zero below 6 and one C3v zero in (2, 6)"):
            raise SystemExit("holes.py: zeros not found")
        brackets = za[0], zc[0]
    lam1, lam2 = illinois(A.det, *brackets[0]), illinois(C.det, *brackets[1])
    check(lam1 < 2 < lam2 < 6, tag + ": zeros not in (0, 2) and (2, 6)")
    # truncation
    trunc = max(abs(refine(Holes(eps, *HIGH, "A1").det, lam1) - lam1),
                abs(refine(Holes(eps, *HIGH, "C3v").det, lam2) - lam2))
    check(trunc < mp.mpf(10) ** (-12), tag + ": truncation change %s" % mp.nstr(trunc, 3))
    # the C3v system also vanishes at lambda_1 (its A1 part)
    h = mp.mpf(10) ** (-9)
    check(C.det(lam1 - h) * C.det(lam1 + h) < 0, tag + ": the C3v system does not vanish at lambda_1")
    # eigenfunctions: boundary values on the four circles and the orbit sum
    polar_angles = [mp.mpf(x) for x in ("0.4", "1.3", "2.1", "2.9")]
    azimuths = [mp.mpf(x) for x in ("0.2", "1.7", "3.3", "4.6")]
    inner = [[mp.sin(a) * mp.cos(b), mp.sin(a) * mp.sin(b), mp.cos(a)] for a in polar_angles for b in azimuths]
    inner = [x for x in inner if all(polar(x, f)[0] > 2 * eps for f in FR)]
    bnd, orbit = 0, {}
    for name, system, lam in (("A1", A, lam1), ("T2", C, lam2)):
        u = system.eigenfunction(lam)
        umax = max(abs(u(x)) for x in inner)
        for j in range(4):
            for t in ("0.37", "1.91", "4.05"):
                bnd = max(bnd, abs(u(on_circle(FR[j], eps, mp.mpf(t)))) / umax)
        orbit[name] = max(abs(sum(u([s[0] * x[0], s[1] * x[1], s[2] * x[2]]) for s in V4)) / umax
                          for x in inner[::3])
    check(bnd < mp.mpf(10) ** (-8), tag + ": boundary values %s" % mp.nstr(bnd, 3))
    check(orbit["T2"] < mp.mpf(10) ** (-12) and orbit["A1"] > 1,
          tag + ": orbit sums A1 %s, T2 %s" % (mp.nstr(orbit["A1"], 3), mp.nstr(orbit["T2"], 3)))
    return lam1, lam2, dict(trunc=trunc, bnd=bnd)


# ---------------------------------------------------------------- the comparison cap
def cap(lam1):
    """beta with lambda_1(S^2 minus B_beta) = lam1 < 2, and lambda_2 of that cap."""
    nu1 = nu_of(lam1)
    beta = illinois(lambda th: F(0, nu1, th), mp.mpf(10) ** (-8), mp.pi / 2)
    lam2C = illinois(lambda lam: F(1, nu_of(lam), beta), mp.mpf(2), mp.mpf(6))
    return beta, lam2C


def fd(R, V, count, N):
    """lowest eigenvalues of -(J u')' + V J u = L J u on (0, R), u(R) = 0, J = sin r: cell-centred
    finite differences in symmetric form, cut at r0 = 10^-5 R with a no-flux condition."""
    r0 = R * 1e-5
    h = (R - r0) / N
    rc = r0 + (np.arange(N) + 0.5) * h
    re = r0 + np.arange(N + 1) * h
    Jc, Je = np.sin(rc), np.sin(re)
    Je[0] = 0.0
    diag = (Je[1:] + Je[:-1]) / h ** 2 + V(rc) * Jc
    diag[-1] += Je[-1] / h ** 2  # Dirichlet: ghost value -u at R + h/2
    off = -Je[1:-1] / h ** 2
    return eigh_tridiagonal(diag / Jc, off / np.sqrt(Jc[1:] * Jc[:-1]), select="i",
                            select_range=(0, count - 1), eigvals_only=True)


def fd_rich(R, V, count):
    a, b = fd(R, V, count, 4000), fd(R, V, count, 8000)
    return (4 * b - a) / 3, np.abs(b - a)


def cap_control(beta, lam1, lam2C):
    """finite differences for the cap of radius pi - beta: degree 0 (two eigenvalues), 1, 2."""
    R = float(mp.pi - beta)
    e0, d0 = fd_rich(R, lambda r: 0 * r, 2)
    e1, d1 = fd_rich(R, lambda r: 1 / np.sin(r) ** 2, 1)
    e2, _ = fd_rich(R, lambda r: 4 / np.sin(r) ** 2, 1)
    tag = "cap beta=%s" % mp.nstr(beta, 6)
    check(abs(e0[0] - float(lam1)) < 1e-9 + d0[0], tag + ": lambda_1 differs from finite differences")
    check(abs(e1[0] - float(lam2C)) < 1e-9 + d1[0], tag + ": lambda_2 differs from finite differences")
    check(e0[1] > float(lam2C) and e2[0] > float(lam2C),
          tag + ": lambda_2(C) is not the degree-one eigenvalue")
    return max(abs(e0[0] / float(lam1) - 1), abs(e1[0] / float(lam2C) - 1))


def compare(eps, brackets=None):
    nfail = len(FAIL)
    eps = mp.mpf(eps)
    lam1, lam2, info = lambda_12(eps, brackets)
    beta, lam2C = cap(lam1)
    fdrel = cap_control(beta, lam1, lam2C)
    r = dict(eps=eps, lam1=lam1, lam2=lam2, beta=beta, lam2C=lam2C, diff=lam2 - lam2C)
    print("%s eps=%-10s lambda_1=%-13s lambda_2=%-13s beta=%-10s lambda_2(C)=%-13s "
          "lambda_2-lambda_2(C)=%+.4e  [trunc %.0e, boundary %.0e, cap fd %.0e]"
          % ("PASS" if len(FAIL) == nfail else "    ", mp.nstr(eps, 6), mp.nstr(lam1, 11),
             mp.nstr(lam2, 11), mp.nstr(beta, 7), mp.nstr(lam2C, 11), float(r["diff"]),
             float(info["trunc"]), float(info["bnd"]), fdrel), flush=True)
    return r


def main():
    # the basis: Legendre's equation F'' + cot(theta) F' + (lambda - m^2/sin^2 theta) F = 0
    worst = 0
    for m in (0, 1, 3, 6):
        for lam in ("0.4", "2.4"):
            nu = nu_of(lam)
            for th in ("0.3", "1.9", "2.8"):
                f = lambda x: F(m, nu, x)
                th = mp.mpf(th)
                d0, d1, d2 = f(th), mp.diff(f, th), mp.diff(f, th, 2)
                terms = [d2, mp.cot(th) * d1, (mp.mpf(lam) - m * m / mp.sin(th) ** 2) * d0]
                worst = max(worst, abs(sum(terms)) / sum(abs(x) for x in terms))
    check(worst < mp.mpf(10) ** (-12), "Legendre equation residual %s" % mp.nstr(worst, 3))
    rec = 0
    for lam in ("0.4", "2.4", "5.5"):
        nu = nu_of(lam)
        for th in ("0.001", "0.3", "1.2", "1.6", "1.9", "2.4", "3.1"):
            th = mp.mpf(th)
            rec = max(rec, max(abs(a / F(m, nu, th) - 1) for m, a in enumerate(F_orders(9, nu, th))))
    check(rec < mp.mpf(10) ** (-15), "order recurrence %s" % mp.nstr(rec, 3))
    print("PASS basis functions: Legendre's equation (relative residual %s), order recurrence against "
          "the formula (relative difference %s)" % (mp.nstr(worst, 2), mp.nstr(rec, 2)), flush=True)
    # a single hole: the diagonal multipole system against finite differences
    for lam1 in ("0.3", "1.2", "1.9"):
        nfail = len(FAIL)
        beta, lam2C = cap(mp.mpf(lam1))
        rel = cap_control(beta, mp.mpf(lam1), lam2C)
        if len(FAIL) == nfail:
            print("PASS single hole of radius %s: lambda_1 = %s, lambda_2 = %s; finite differences "
                  "agree to %.0e" % (mp.nstr(beta, 8), lam1, mp.nstr(lam2C, 11), rel), flush=True)
    # four holes
    rows = []
    for eps, sign in CASES:
        r = compare(eps)
        check(r["diff"] * sign > 0, "eps=%s: lambda_2 - lambda_2(C) has the wrong sign" % eps)
        rows.append(r)
    check(all(a["lam1"] > b["lam1"] and a["lam2"] > b["lam2"] for a, b in zip(rows, rows[1:])),
          "eigenvalues not decreasing as eps decreases")
    # the crossover: one secant step in log eps; lambda_1 and lambda_2 at eps* lie between their
    # values at the two neighbours (domain monotonicity), which therefore bracket the zeros
    a, b = [r for r in rows if mp.nstr(r["eps"], 6) in ("0.0099", "0.0098")]
    xa, xb = mp.log(a["eps"]), mp.log(b["eps"])
    eps_s = mp.exp((xa * b["diff"] - xb * a["diff"]) / (b["diff"] - a["diff"]))
    r = compare(eps_s, ((b["lam1"], a["lam1"]), (b["lam2"], a["lam2"])))
    check(abs(r["diff"]) < mp.mpf("0.01") * min(abs(a["diff"]), abs(b["diff"])), "secant step not accurate")
    check(abs(r["lam1"] - mp.mpf("0.50")) < mp.mpf("0.005"), "lambda_1 at the crossover does not round to 0.50")
    print("PASS crossover: lambda_2(Omega_eps) - lambda_2(C) changes sign between eps = 0.0099 and 0.0098, "
          "near eps* = %s, where lambda_1(Omega_eps) = %s (remark: near 0.00985 and about 0.5045)"
          % (mp.nstr(eps_s, 4), mp.nstr(r["lam1"], 4)), flush=True)
    # large holes: lambda_1 >= 2, where the theorem labelled thm:sphere applies
    A = Holes(mp.mpf("0.25"), *LOW, "A1")
    z = sign_changes(A.det, GRID_A1)
    lam1 = illinois(A.det, *z[0])
    lam1b = refine(Holes(mp.mpf("0.25"), *HIGH, "A1").det, lam1)
    check(len(z) == 1 and lam1 > 2 and abs(lam1b - lam1) < mp.mpf(10) ** (-12), "eps=0.25: lambda_1")
    print("PASS eps=0.25: lambda_1 = %s > 2, so for eps >= 0.25 the theorem labelled thm:sphere applies"
          % mp.nstr(lam1, 11), flush=True)
    if FAIL:
        raise SystemExit("holes.py: %d FAILURES" % len(FAIL))
    print("PASS holes.py", flush=True)


if __name__ == "__main__":
    main()
