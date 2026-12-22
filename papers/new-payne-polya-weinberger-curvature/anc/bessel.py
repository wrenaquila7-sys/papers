"""The lemma labelled lem:bessel and formula (Eformula) of section sec:min, Euclidean data, R = 1.

With nu = n/2 - 1, alpha = j_{nu,1}, beta = j_{nu+1,1}, lambda = alpha^2, lambda' = beta^2 and
delta = lambda' - lambda, the profiles are phi = r^-nu J_nu(alpha r), chi = r^-nu J_{nu+1}(beta r),
g = chi/(s phi) with g(1) = 1.  Closed forms used for the grid:
    varrho = -phi'/(r phi) = alpha J_{nu+1}(alpha r) / (r J_nu(alpha r)),
    Q = r g'/g = beta r J_nu(beta r)/J_{nu+1}(beta r) - (n - 1) + r^2 varrho,
both from z J_mu'(z) = mu J_mu(z) - z J_{mu+1}(z) = z J_{mu-1}(z) - mu J_mu(z).  At a subset of
points Q is also computed as r g'/g with a numerical derivative, as a control on the closed form.

Checked for n = 2, ..., 60 and n = 80, 100, 150, 200:
  (1) varrho > lambda/n, Q >= 1 - delta r^2/n on a grid of (0, 1) that includes r = 10^-k and
      1 - 10^-k for k = 1, ..., 8, and delta > n;
  (2) the Riccati equations r varrho' = lambda - n varrho + r^2 varrho^2 (proof of the lemma) and
      r Q' = -Q^2 - (n-2) Q + 2 r^2 varrho Q + (n-1) - delta r^2, with numerical derivatives;
  (3) (Eformula): E computed from its definition (numerical derivatives of W = 1 - g^2 and
      h = W phi'/phi) equals n g^2 (delta/n - (1-Q)/r^2) + n (1-g^2)(varrho - lambda/n), and E >= 0;
  (4) the step "both sides of (pointwise) are affine in t with difference (1-t)E", at t = 0.3;
  (5) K_2 < 4, used in the remark labelled rem:cyl.
"""

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import mpmath as mp

if not __debug__:
    raise SystemExit("Enable assertions")

mp.mp.dps = 40
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL", msg, flush=True)
    return cond


class Euclid:
    def __init__(self, n):
        self.n = n
        self.nu = mp.mpf(n) / 2 - 1
        self.al = mp.besseljzero(self.nu, 1)
        self.be = mp.besseljzero(self.nu + 1, 1)
        self.lam, self.lamp = self.al ** 2, self.be ** 2
        self.delta = self.lamp - self.lam
        # g(1) = 1: s = lim chi/phi = beta J'_{nu+1}(beta) / (alpha J'_nu(alpha))
        self.s = (self.be * mp.besselj(self.nu + 1, self.be, derivative=1)
                  / (self.al * mp.besselj(self.nu, self.al, derivative=1)))

    def phi(self, r):
        return r ** (-self.nu) * mp.besselj(self.nu, self.al * r)

    def chi(self, r):
        return r ** (-self.nu) * mp.besselj(self.nu + 1, self.be * r) / self.s

    def g(self, r):
        return mp.besselj(self.nu + 1, self.be * r) / (self.s * mp.besselj(self.nu, self.al * r))

    def rho(self, r):
        a = self.al * r
        return self.al * mp.besselj(self.nu + 1, a) / (r * mp.besselj(self.nu, a))

    def Q(self, r):
        b = self.be * r
        return b * mp.besselj(self.nu, b) / mp.besselj(self.nu + 1, b) - (self.n - 1) + r * r * self.rho(r)

    def rho_Q(self, r):
        """both closed forms from four Bessel values"""
        a, b = self.al * r, self.be * r
        rho = self.al * mp.besselj(self.nu + 1, a) / (r * mp.besselj(self.nu, a))
        return rho, b * mp.besselj(self.nu, b) / mp.besselj(self.nu + 1, b) - (self.n - 1) + r * r * rho


def grid():
    rs = [mp.mpf(i) / 400 for i in range(1, 400)]
    rs += [mp.mpf(10) ** (-k) for k in range(1, 9)]
    rs += [1 - mp.mpf(10) ** (-k) for k in range(1, 9)]
    return sorted(set(rs))


def run(n, fine=True):
    E = Euclid(n)
    lam, delta = E.lam, E.delta
    tag = "n=%d" % n
    nfail = len(FAIL)
    check(delta > n, tag + " delta > n fails")
    rs = grid() if fine else grid()[::8] + grid()[-16:]
    minrho, minQ = mp.inf, mp.inf
    for r in rs:
        rho, Q = E.rho_Q(r)
        a = rho - lam / n
        b = Q - (1 - delta * r * r / n)
        check(a > 0, tag + " varrho > lambda/n fails at r=%s" % mp.nstr(r, 8))
        check(b >= 0, tag + " Q >= 1 - delta r^2/n fails at r=%s" % mp.nstr(r, 8))
        # relative margins (the differences vanish like r^2 at 0)
        minrho = min(minrho, a / r ** 2)
        minQ = min(minQ, b / r ** 2)
    # differential identities at a subset of points
    worst = dict(rho_riccati=0, Q_riccati=0, Q_closed=0, Eformula=0, affine=0)
    sub = [mp.mpf(k) / 13 for k in range(1, 13)] + [mp.mpf("1e-3"), 1 - mp.mpf("1e-3")]
    minE = mp.inf
    for r in sub:
        rho, Q = E.rho(r), E.Q(r)
        drho = mp.diff(E.rho, r)
        res = r * drho - (lam - n * rho + r * r * rho ** 2)
        worst["rho_riccati"] = max(worst["rho_riccati"], abs(res) / (abs(r * drho) + lam + n * rho + r * r * rho ** 2))
        dQ = mp.diff(E.Q, r)
        rhs = [-Q ** 2, -(n - 2) * Q, 2 * r * r * rho * Q, mp.mpf(n - 1), -delta * r * r]
        worst["Q_riccati"] = max(worst["Q_riccati"], abs(r * dQ - sum(rhs)) / (abs(r * dQ) + sum(abs(x) for x in rhs)))
        g = E.g(r)
        g1 = mp.diff(E.g, r)
        worst["Q_closed"] = max(worst["Q_closed"], abs(r * g1 / g - Q) / (1 + abs(Q)))
        # E from its definition, with W = 1 - g^2 and h = W phi'/phi
        Wf = lambda x: 1 - E.g(x) ** 2
        hf = lambda x: -x * E.rho(x) * Wf(x)
        W, W1, W2 = Wf(r), mp.diff(Wf, r), mp.diff(Wf, r, 2)
        h, h1 = hf(r), mp.diff(hf, r)
        Edef = (W2 / 2 - W1 / (2 * r) + h1 - h / r + h * h / W) - (g * g / r ** 2 - g1 ** 2)
        Eform = n * g * g * (delta / n - (1 - Q) / r ** 2) + n * (1 - g * g) * (rho - lam / n)
        worst["Eformula"] = max(worst["Eformula"], abs(Edef - Eform) / (1 + abs(Eform)))
        minE = min(minE, Eform)
        # (pointwise) at t: left delta G^2 - |grad F|^2, right lambda w + Lap w / 2 + div X + |X|^2/w
        t = mp.mpf("0.3")
        left = delta * g * g - (g1 ** 2 * t + g * g * (n - t) / r ** 2)
        right = lam * W + (W2 * t + W1 * (n - t) / r) / 2 + h1 * t + h * (n - t) / r + h * h * t / W
        worst["affine"] = max(worst["affine"], abs((left - right) - (1 - t) * Edef) / (1 + abs(Edef)))
    check(minE >= 0, tag + " E >= 0 fails")
    tol = mp.mpf(10) ** (-25)
    for k, v in worst.items():
        check(v < tol, tag + " %s residual %s" % (k, mp.nstr(v, 3)))
    if len(FAIL) == nfail:
        print("PASS n=%-3d delta-n=%-12s min (varrho-lambda/n)/r^2=%-11s min (Q-1+delta r^2/n)/r^2=%-11s "
              "resid %s" % (n, mp.nstr(delta - n, 8), mp.nstr(minrho, 5), mp.nstr(minQ, 5),
                            mp.nstr(max(worst.values()), 1)), flush=True)


def main():
    for n in list(range(2, 61)) + [80, 100, 150, 200]:
        run(n, fine=True)
    # rem:cyl: the flat cylinder example needs K_2 < 4
    K2 = (mp.besseljzero(1, 1) / mp.besseljzero(0, 1)) ** 2
    check(K2 < 4, "K_2 < 4 fails")
    print("PASS K_2 = (j_{1,1}/j_{0,1})^2 = %s < 4 (remark rem:cyl)" % mp.nstr(K2, 8), flush=True)
    if FAIL:
        raise SystemExit("bessel.py: %d FAILURES" % len(FAIL))
    print("PASS bessel.py", flush=True)


if __name__ == "__main__":
    main()
