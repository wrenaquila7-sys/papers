"""ivhess.py -- second-order forward AD over arb balls (value, gradient, Hessian), for the local argument at a tight point.
Same elementary-function interface as ivcore.AD, so ivcore.geom runs on it unchanged."""
from flint import arb
import ivcore as C

ZERO = C.ZERO
ONE = C.ONE
n = 3


class AD2:
    __slots__ = ('v', 'g', 'H')

    def __init__(self, v, g, H):
        self.v = v; self.g = g; self.H = H   # H: list of lists (full symmetric)

    @staticmethod
    def const(c):
        return AD2(arb(c), [ZERO] * n, [[ZERO] * n for _ in range(n)])

    def _lift(self, o):
        return o if isinstance(o, AD2) else AD2.const(o)

    def __add__(self, o):
        o = self._lift(o)
        return AD2(self.v + o.v, [a + b for a, b in zip(self.g, o.g)],
                   [[self.H[i][j] + o.H[i][j] for j in range(n)] for i in range(n)])
    __radd__ = __add__

    def __neg__(self):
        return AD2(-self.v, [-a for a in self.g], [[-self.H[i][j] for j in range(n)] for i in range(n)])

    def __sub__(self, o):
        return self + (-self._lift(o))

    def __rsub__(self, o):
        return self._lift(o) + (-self)

    def __mul__(self, o):
        if not isinstance(o, AD2):
            o = arb(o) if not isinstance(o, arb) else o
            return AD2(self.v * o, [a * o for a in self.g], [[self.H[i][j] * o for j in range(n)] for i in range(n)])
        u, w = self, o
        return AD2(u.v * w.v, [u.v * b + w.v * a for a, b in zip(u.g, w.g)],
                   [[u.H[i][j] * w.v + u.g[i] * w.g[j] + u.g[j] * w.g[i] + u.v * w.H[i][j] for j in range(n)] for i in range(n)])
    __rmul__ = __mul__

    def recip(self):
        r = 1 / self.v
        r2 = r * r
        r3 = r2 * r
        return AD2(r, [-a * r2 for a in self.g],
                   [[-self.H[i][j] * r2 + 2 * self.g[i] * self.g[j] * r3 for j in range(n)] for i in range(n)])

    def __truediv__(self, o):
        if not isinstance(o, AD2):
            return self * (1 / arb(o))
        return self * o.recip()

    def __rtruediv__(self, o):
        return self.recip() * o

    def _unary(self, f0, f1, f2):
        return AD2(f0, [f1 * a for a in self.g],
                   [[f2 * self.g[i] * self.g[j] + f1 * self.H[i][j] for j in range(n)] for i in range(n)])

    def _sin_cos(self):
        s, c = self.v.sin_cos()
        return self._unary(s, c, -s), self._unary(c, -s, -c)

    def _sqrt(self):
        r = self.v.sqrt()
        return self._unary(r, 1 / (2 * r), -1 / (4 * r * self.v))

    def _atan(self):
        d = 1 / (1 + self.v * self.v)
        return self._unary(self.v.atan(), d, -2 * self.v * d * d)

    def _asin(self):
        w = 1 - self.v * self.v
        rw = w.sqrt()
        return self._unary(self.v.asin(), 1 / rw, self.v / (w * rw))


def smooth_hessian(ineq, R, y0, y1):
    """value, gradient and Hessian enclosures of the SMOOTH part tau - sum lam_k alpha_k - c over the box (arb intervals)."""
    def var(x, i):
        g = [ZERO] * n; g[i] = ONE
        return AD2(x, g, [[ZERO] * n for _ in range(n)])
    g = C.geom(var(R, 0), var(y0, 1), var(y1, 2))
    f = g['tau'] - ineq.c
    for k in range(3):
        f = f - g['alpha'][k] * ineq.lam[k]
    return f


def tables_vanish(ineq, R, y0, y1):
    """True iff on the box every table term is identically zero (all touched cells have four zero nodes)."""
    g = C.geom(R, y0, y1)
    for k in range(3):
        tm = ineq.terms[k]
        if tm is None:
            continue
        S = g['s'][k] if tm.sigma == 1 else -g['s'][k]
        v, gt, gs = tm.T.enclose(g['theta'][k], S, need_grad=True)
        if not (v.is_zero() and gt.is_zero() and gs.is_zero()):
            return False
    return True


def pd_3x3(H):
    """sufficient test that every symmetric matrix in the interval matrix H is positive definite: the principal minors of
    orders 1, 2, 3 taken from the upper left corner (interval extensions) have positive lower bounds (Sylvester).
    Returns (ok, minors)."""
    m1 = H[0][0]
    m2 = H[0][0] * H[1][1] - H[0][1] * H[0][1]
    m3 = (H[0][0] * (H[1][1] * H[2][2] - H[1][2] * H[1][2]) - H[0][1] * (H[0][1] * H[2][2] - H[1][2] * H[0][2])
          + H[0][2] * (H[0][1] * H[1][2] - H[1][1] * H[0][2]))
    return (m1 > 0 and m2 > 0 and m3 > 0), (m1, m2, m3)
