"""Rational bounds for the nonzero spectrum at a minimizing network."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt


@lru_cache(None)
def H(t):
    return sum(Q(1, j) for j in range(1, t + 1))


def root(x, upper=True):
    """One-sided square root on a mesh of size 10^(-10)."""
    assert x >= 0
    return Q(isqrt(int(x * 10**20)) + int(upper), 10**10)


def log_bounds(x):
    """Reduce to [1,2], then use the series for twice the inverse tanh."""
    assert isinstance(x, Q) and x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1

    def partial(y):
        z = (y - 1) / (y + 1)
        return 2 * sum(z**j / j for j in range(1, 33, 2))

    lower = k * partial(Q(2)) + partial(x)
    return lower, lower + Q(1 + k, 10**16)


def spectral_interval(n, h, k):
    """Check h and h/k. Return the number of boxes visited."""
    t = n - 1
    f = Q(1, t)
    s = 1 + (1 - f) / H(t)
    D = s * t / n
    low = h / k
    assert 0 < low <= 1 <= h and h > s
    assert h*h >= 2*s*(D - (h - s)**2 / (n*s))
    if n <= 11:
        assert 1 + Q(2 * (n*n // 4), n) * (h * H(t) - 1) <= k
        return 0

    beta = {34: Q(4), 35: Q(4), 36: Q(28, 5)}.get(n, Q(0))
    x = H(t)*low**2 / (n + beta)
    assert 0 < x and x*(1 + beta) < Q(1, 2)
    assert D > 1 and t > 2*D
    z0 = Q(29, 25) if beta else Q(6, 5)
    lower, upper = log_bounds(1 + z0)
    A = (1 + 2/z0)*upper - 2
    B = (z0 - lower)/z0**2
    assert A > 0 and B > 0

    @lru_cache(None)
    def target(w):
        z = x*(1 + beta*w)
        return (1 - z)*log_bounds((1 - z)/z)[0] / H(t)

    @lru_cache(None)
    def crude(d):
        z = 2*D/d
        return d*((1 + 1/z)*log_bounds(1 + z)[1] - 1)

    count = 0

    def visit(a, b, y, d, p, q, depth):
        # r in [a,b], degree in [y,d], squared eigenvector entry in [p,q].
        nonlocal count
        count += 1
        d = min(d, s/(1 + a))
        if y > d:
            return
        alpha = max(0, 1 + f - low/y)**2 if y > 0 else 0
        if alpha > 0:
            q = min(q, (b - f)/(alpha + (1 + f)*(b - f)))
            if p > q:
                return
        if d + (1 - a)*crude(d) <= target(q):
            return

        U = h*(b - f) - (h - low)*alpha*p
        V = U - y*(a - f)**2
        if V < 0:
            return
        # The upper bound on E increases with the degree at fixed U.
        g = b + 2*f*b - f*f
        assert n*g >= (1 + a)**2
        E = n*d - (d*(1 + a))**2 / (d*g + U)
        if E < 0:
            return
        v = min(D, 1 - y/t + root((b - f)*t*(D - 1 + d/t)))
        if y > low and s > 2*low:
            v = min(v, D - (s - low)**2/s * (1 - low/y)**2*p)
        mass = (t - 2*y)/2
        F2 = E / (root(4 + E/mass, False) + 2)**2
        z = min(F2/9, V)
        term = d*b - 2*y*a*a
        if b < Q(1, 2):
            term = min(term, d*b*(1 - 2*a))
        G = v + term + root(F2*z) - 3*z/2
        if d*(1 + A*(1 - a)) + B*G <= target(q):
            return

        # Prove both halves, or reject if the depth limit is reached.
        assert depth < 35, (n, a, b, y, d, p, q)
        widths = [2*(b - a), (d - y)/15, q - p if beta else 0]
        axis = widths.index(max(widths))
        box = [a, b, y, d, p, q]
        left, right = box.copy(), box.copy()
        mid = (box[2*axis] + box[2*axis + 1])/2
        left[2*axis + 1] = right[2*axis] = mid
        visit(*left, depth + 1)
        visit(*right, depth + 1)

    visit(f, Q(1), Q(0), D, Q(0), Q(1), 0)
    return count
