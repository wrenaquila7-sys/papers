"""Exact scalar bounds through dimension 24 and cone comparisons.

Run with python3 -I -B anc/verify.py from the source directory.
Uses only Python integers and rational numbers. No inputs or data files.
"""

from fractions import Fraction as F
from math import isqrt

K = 22
J = 80
DELTA = F(1, 80)
N = 512
D = 2**42
Q = 2 * N * D
EPS = F(7, 100007)


def atan_bounds(x):
    """Two consecutive partial sums enclose atan(x), for either sign of x."""
    assert abs(x) <= F(1, 2)
    term = x
    total = F(0)
    for j in range(50):
        total += term / (2 * j + 1)
        term *= -x * x
    other = total + term / 101
    return min(total, other), max(total, other)


def pi_bounds():
    # atan(1/2) + atan(1/3) = pi/4 by the addition formula.
    a, b = atan_bounds(F(1, 2))
    c, d = atan_bounds(F(1, 3))
    return 4 * (a + c), 4 * (b + d)


PI_LO, PI_HI = pi_bounds()


def alphas(pi, limit=K + 1):
    values = [F(0), F(2), pi]
    for k in range(3, limit + 1):
        values.append(values[k - 2] * (k - 1) / (k - 2))
    return values


ALPHA_LO = alphas(PI_LO)
ALPHA_HI = alphas(PI_HI)


def lambda_lower(s):
    """One-sided recurrence for lambda_k at a positive rational knot."""
    if s <= F(1, 2):
        angle = PI_HI / 2 - atan_bounds(s)[0]
    elif s <= 2:
        angle = PI_HI / 4 + atan_bounds((1 - s) / (1 + s))[1]
    else:
        angle = atan_bounds(1 / s)[1]
    # angle >= atan(1/s). Enclose sqrt(r) between consecutive dyadics.
    r = 1 + s * s
    scale = 2**100
    n = isqrt((r.numerator * scale**2) // r.denominator)
    lo, hi = F(n, scale), F(n + 1, scale)
    assert lo**2 <= r < hi**2
    values = [F(0), lo - s, 1 - s * angle]
    for k in range(3, K + 2):
        upper = (hi if k % 2 else 1) / r**((k - 1) // 2)
        values.append(((k - 1) * values[k - 2] - upper) / (k - 2))
    return values


def initial_cap(k):
    """Quadratic minorant of the small-slope polynomial at delta."""
    # Write the bracket as a + b*u + c*u*(1-u), rounding each down.
    t_lo = PI_LO * (k - 1) * DELTA**2 / 6
    t_hi = PI_HI * (k - 1) * DELTA**2 / 6
    a = ((-ALPHA_HI[k] * DELTA / 2 + t_lo) * Q) // 1
    b = (-2 * t_hi * Q) // 1
    c = (ALPHA_LO[k] * PI_LO * max(0, k - 2) * DELTA**3 * Q) // 12
    loss = -((-4 * Q * DELTA) // N**2)
    cap = [0]
    for j in range(1, N + 1):
        w = j * (N - j)
        right = 2 * j * D + w * (a * N**2 + b * j * N + c * w) // N**4
        middle = (cap[-1] + right) // 2 - loss
        assert cap[-1] <= middle <= right
        cap.extend((middle, right))
    assert cap[-1] == Q
    return cap


def advance(cap, g, lower, slope):
    """Return a new row of quadratic Bernstein coefficients in units 1/Q.

    On each subinterval the old row g at index k-1 dominates the line
    with endpoint coefficients x and y. Each increment is bounded using
    the corresponding endpoint of this line. The cap is at index k in
    the previous column.
    """
    row = [0]
    for j in range(0, 2 * N, 2):
        x = g[j]
        y = min(g[j + 2], 2 * g[j + 1] - x)
        middle = min(cap[j + 1], row[-1] + lower + slope * x // Q)
        candidate = middle + lower + slope * y // Q
        right = min(cap[j + 2], candidate)
        assert 0 <= row[-1] <= middle <= right <= Q
        row.extend((middle, right))
    assert row[-1] == Q
    return row, candidate - Q


def cone_parts(m, s, pi, angle, inv_root):
    """Positive and subtracted sums in the cone formula, both monotone
    in pi, atan(s) and 1/sqrt(1+s*s) for fixed positive s.
    """
    a = [F(1), alphas(pi, m)[m]]
    power = [F(1), inv_root]
    u = [angle, s * inv_root]
    for k in range(2, m + 1):
        a.append(a[k - 2] * 2 * pi * (m + 1 - k) / (k * (k - 1)))
        power.append(power[k - 2] / (1 + s * s))
        u.append((s * power[k] + (k - 1) * u[k - 2]) / k)
    plus, minus = F(0), F(1, 2)
    for j in range(m + 1):
        k = m - j
        weight = a[j] * s**j
        plus += weight * (power[k] + k * s * u[k]) / (j + 1)
        minus += weight / 2
    return plus, minus


def cone_interval(m, s):
    scale = 2**80
    p = (scale * PI_LO) // 1
    assert PI_HI * scale < p + 1
    lo, hi = F(p, scale), F(p + 1, scale)
    angles = (lo / 4, hi / 4) if s == 1 else atan_bounds(s)
    square = scale**2 / (1 + s * s)
    n = isqrt(square // 1)
    assert n**2 <= square < (n + 1)**2
    a, b = cone_parts(m, s, lo, angles[0], F(n, scale))
    c, d = cone_parts(m, s, hi, angles[1], F(n + 1, scale))
    return a - d, c - b


def cones():
    for s, first in [(F(1), 42), (F(1, 2), 29), (F(1, 10), 24)]:
        for d in range(2, first + 1):
            lo, hi = cone_interval(d - 1, s)
            assert lo <= hi
            assert (lo > 0 if d < first else hi < 0), (s, d)
        print(f"Radius {s}, first negative cone difference in dimension {first}")
    lo, hi = cone_interval(23, F(423, 5000))
    assert -EPS < lo <= hi < -F(677, 10**7)


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so that all tests are active")
    assert F(314159, 100000) < PI_LO <= PI_HI < F(314160, 100000)
    assert min(ALPHA_LO[1:]) >= 2 and max(ALPHA_HI) < 12
    assert 11 - 7 * PI_HI / 2 - 22 * DELTA**2 > F(1, 1200) > F(22, 8 * J**2)
    origin = F(23, 2) - 11 * PI_HI / 3 - F(23 * 25, 24) * DELTA**2
    assert DELTA**2 * (origin - F(23, 8 * J**2)) > -EPS
    assert 1 / (1 - EPS) == F(100007, 100000)
    rows = [[j * D for j in range(2 * N + 1)]]
    rows.extend(initial_cap(k) for k in range(1, K + 1))
    previous = DELTA
    ends, margins, bounds = [], [], []
    denominator = 3 * N * Q * D
    for i in range(1, 8 * J + 1):
        h = DELTA * 2**(i // J) / J
        s = h * (J + i % J)
        assert s - previous == DELTA * 2**((i - 1) // J) / J <= h
        lam = lambda_lower(s)
        for k in range(1, K + 2):
            # Two-sided Taylor bounds, with room for downward rounding.
            quartic = 1 + k * s**2 / 2 - k * (k + 2) * s**4 / 24
            assert lam[k] >= quartic - ALPHA_HI[k] * s / 2 - F(1, 2**80), (i, k)
            assert lam[k] <= (quartic - ALPHA_LO[k] * s / 2
                              + F(k * (k + 2) * (k + 4), 240) * s**6), (i, k)
            penalty = k * h**2 / (8 * (1 + previous**2)**(1 + k // 2))
            lower = ((lam[k] - penalty) * D) // 1
            slope = (ALPHA_LO[k] * s * D) // 1
            assert lower <= D * (lam[k] - penalty) < lower + 1, (i, k)
            assert slope <= D * s * ALPHA_LO[k] < slope + 1, (i, k)
            assert 0 <= lower <= D and 0 < slope <= 40 * D
            if i == 8 * J:
                lower = 0
            g = rows[k - 1]
            if k <= K:
                rows[k], excess = advance(rows[k], g, lower, slope)
                ends.append((excess, i, k))
            if k >= K:
                # Integral = total / (3*N*Q). Shared endpoints count twice.
                total = sum(g) + sum(g[2:-1:2])
                margin = slope * total - (D - lower) * (3 * N * Q)
                if k == K:
                    assert margin > 0
                    margins.append((margin, i))
                else:
                    assert F(margin, denominator) > -EPS
                    bounds.append((margin, i, s))
        previous = s
    assert previous == F(16, 5)
    assert len(ends) == 8 * J * K and len(margins) == len(bounds) == 8 * J
    excess, i, k = min(ends)
    margin, column = min(margins)
    print(f"{len(ends)} rows, {len(margins)} strict integral tests")
    print(f"Minimum final surplus = {excess}/{Q} at i={i}, k={k}")
    print(f"Minimum integral margin = {margin}/{denominator} at i={column}")
    bound, column, s = min(bounds)
    print(f"Minimum bound for M_23 = {bound}/{denominator} at i={column}, s={s}")
    cones()
    print("All checks passed.")


if __name__ == "__main__":
    verify()
