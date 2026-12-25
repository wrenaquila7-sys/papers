# Ancillary file of "The simplex bound for coverings of spheres of dimensions five to ten" (W. Aquila).
# Second verification with the Python standard library only; see README.txt in the parent folder.
"""Truncated power series (jets) with interval coefficients: f(x + u) = sum_{j<=K} f_j u^j + O(u^{K+1}).
Evaluated at an interval base point X, each coefficient f_j encloses {f^(j)(x)/j! : x in X} (inclusion isotonicity),
which is what the Lagrange form of the remainder needs."""
from iv import I, cv

class Jet:
    __slots__ = ('c',)
    K = 3

    def __init__(self, c):
        self.c = c

    @staticmethod
    def const(x, K=None):
        K = Jet.K if K is None else K
        x = cv(x)
        z = I(0, 0)
        return Jet([x] + [z] * K)

    @staticmethod
    def var(x, K=None):
        K = Jet.K if K is None else K
        z = I(0, 0)
        if K == 0:
            return Jet([cv(x)])
        return Jet([cv(x), cv(1)] + [z] * (K - 1))

    def __add__(self, o):
        if isinstance(o, Jet):
            return Jet([a + b for a, b in zip(self.c, o.c)])
        c = list(self.c)
        c[0] = c[0] + o
        return Jet(c)
    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, Jet):
            return Jet([a - b for a, b in zip(self.c, o.c)])
        c = list(self.c)
        c[0] = c[0] - o
        return Jet(c)

    def __rsub__(self, o):
        return -self + o

    def __neg__(self):
        return Jet([-a for a in self.c])

    def __mul__(self, o):
        if isinstance(o, Jet):
            a, b = (self.c, o.c)
            K = len(a) - 1
            return Jet([sum_list([a[i] * b[k - i] for i in range(k + 1)]) for k in range(K + 1)])
        return Jet([a * o for a in self.c])
    __rmul__ = __mul__

    def __truediv__(self, o):
        if isinstance(o, Jet):
            a, b = (self.c, o.c)
            K = len(a) - 1
            q = []
            for k in range(K + 1):
                acc = a[k]
                for i in range(1, k + 1):
                    acc = acc - b[i] * q[k - i]
                q.append(acc / b[0])
            return Jet(q)
        if isinstance(o, int):
            return Jet([a.divint(o) for a in self.c])
        return Jet([a / o for a in self.c])

    def sqrt(self):
        a = self.c
        K = len(a) - 1
        s0 = a[0].sqrt()
        s = [s0]
        two_s0 = s0 * 2
        for k in range(1, K + 1):
            acc = a[k]
            for i in range(1, k):
                acc = acc - s[i] * s[k - i]
            s.append(acc / two_s0)
        return Jet(s)

    def integrate(self, x0):
        """the jet of F with F' = self and F(base) = x0"""
        c = [cv(x0)] + [self.c[j].divint(j + 1) for j in range(len(self.c) - 1)]
        return Jet(c)

    def close(self, mid, half):
        """self is the jet at the midpoint (coefficients 0..K-1 used), mid is not used; see close_tm"""
        raise NotImplementedError

def sum_list(xs):
    acc = xs[0]
    for x in xs[1:]:
        acc = acc + x
    return acc

def close_tm(jm, jc, half):
    """enclosure of f on [m - half, m + half] from the jet jm at the midpoint m and the jet jc over the cell:
    f(m+u) = sum_{j<K} f^(j)(m) u^j/j! + f^(K)(xi) u^K/K!"""
    K = len(jm.c) - 1
    U = I(-cv(half).hi, cv(half).hi)
    acc = jc.c[K]
    for j in range(K - 1, -1, -1):
        acc = acc * U + jm.c[j]
    return acc
