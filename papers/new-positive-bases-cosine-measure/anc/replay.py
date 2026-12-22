#!/usr/bin/env python3
"""Exact arithmetic for The optimal cosine measure of positive bases of size 2n-2.

Run python3 anc/replay.py in the extracted source directory.
Only the Python standard library is used. No floating point arithmetic.
The mathematical arguments about subspaces and polytopes are in main.tex.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import sys

SOURCE = Path(__file__).resolve().parent.parent / "main.tex"
SOURCE_SHA256 = "273f8e41d5595027c3c990f81c1fa2aee7af1f1879fb76a43f2e2577872daa95"
N = 0


def require(condition, name):
    global N
    if not condition:
        raise ValueError(name)
    N += 1


def read_text():
    raw = SOURCE.read_bytes()
    s = raw.decode("ascii")
    require(b"\r" not in raw and raw.endswith(b"\n"), "LF text required")
    require(chr(59) not in s, "unexpected punctuation")
    return raw, " ".join(s.split())


def source_agreement(raw):
    # Includes repeated constants, words, signs, diagram labels and captions.
    # An arbitrary edit of main.tex deliberately invalidates this release.
    require(sha256(raw).hexdigest() == SOURCE_SHA256,
            "main.tex differs from the distributed text")


def unique(s, pattern):
    matches = re.findall(pattern, s)
    require(len(matches) == 1, "missing or ambiguous expression " + pattern)
    return tuple(map(int, matches[0]))


# Sparse polynomials over Q. Each letter denotes one indeterminate.
# A monomial is a sorted word. Rational functions are pairs of polynomials.
def plus(a, b):
    out = a.copy()
    for term, coeff in b.items():
        out[term] = out.get(term, 0) + coeff
    return {key: val for key, val in out.items() if val}


def times(a, b):
    out = {}
    for i, c in a.items():
        for j, d in b.items():
            term = "".join(sorted(i + j))
            out[term] = out.get(term, 0) + c*d
    return {key: val for key, val in out.items() if val}


def derivative(a, letter):
    return {m.replace(letter, "", 1): c*m.count(letter)
            for m, c in a.items() if letter in m}


def poly(a):
    if isinstance(a, dict):
        return a
    if isinstance(a, str):
        return {a: 1}
    if isinstance(a, (int, Q)):
        return {"": a} if a else {}
    raise TypeError("expected rational coefficient or symbol")


class Rat:
    def __init__(self, num, den=1):
        self.n, self.d = poly(num), poly(den)
        if not self.d:
            raise ZeroDivisionError("zero denominator polynomial")

    def __neg__(self):
        return Rat({m: -c for m, c in self.n.items()}, self.d)

    def __add__(self, other):
        b = rat(other)
        if self.d == b.d:
            return Rat(plus(self.n, b.n), self.d)
        return Rat(plus(times(self.n, b.d), times(self.d, b.n)), times(self.d, b.d))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-rat(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        b = rat(other)
        return Rat(times(self.n, b.n), times(self.d, b.d))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = rat(other)
        return self * Rat(b.d, b.n)

    def __rtruediv__(self, other):
        return rat(other) / self

    def __pow__(self, power):
        if not isinstance(power, int) or power < 0:
            raise ValueError("invalid exponent")
        out = Rat(1)
        for _ in range(power):
            out = out * self
        return out

    def diff(self, letter):
        return (Rat(derivative(self.n, letter))*Rat(self.d)
                - Rat(self.n)*Rat(derivative(self.d, letter))) / Rat(self.d)**2


def rat(x):
    return x if isinstance(x, Rat) else Rat(x)


def variables(names):
    return tuple(Rat(x) for x in names)


def eq(a, b, name, roots=None):
    # Clear denominators. Optionally reduce quadratic radicals by z^2 = c.
    num = (rat(a)-rat(b)).n
    for letter, square in (roots or {}).items():
        out = {}
        for m, c in num.items():
            k, r = divmod(m.count(letter), 2)
            term = "".join(sorted(m.replace(letter, "") + letter*r))
            out = plus(out, {term: c * square**k})
        num = out
    require(not num, name + " residual " + str(num)[:180])


def positive(expr, name):
    # Only for expressions in independent, strictly positive variables.
    e = rat(expr)
    require(bool(e.n) and all(c > 0 for c in e.n.values())
            and all(c > 0 for c in e.d.values()), name)


def integer_cost(n, k):
    a, b = divmod(n, k)
    return (k-b)*a*a+b*(a+1)**2


def dimensions():
    a, b, k, m, g, s, r, n, h, j, d, t = variables("abkmgsrnhjdt")
    eq(a*a+b*b-((a-1)**2+(b+1)**2), 2*(a-b-1), "balancing move")
    positive(2*((b+1+t)-b-1), "balancing gap for a=b+1+t")
    eq((g+s-k)+(m-s-g), m-k, "direct sum dimension")
    eq(2*(g-k)+s+((n+k)-s-2*g), n-k, "dimension budget")
    eq((j+s-(g+s-k))+(g-j), k, "number of pieces after a start")
    eq((h+d)+(n-h-d), n, "sum after a start")
    eq(j-(j+s-(g+s-k)), g-k, "excess bounded by number of starting groups")
    eq((2-s)+s-1, 1, "interval excess from the endpoints")
    eq(j+2-2, j, "planar excess when S has size two")
    eq((k+2)+k, 2*(k+2)-2, "main cardinality")
    eq(n+1+n-3, 2*n-2, "redundant configuration cardinality")
    eq((k+2)+4, k+6, "main bound")
    eq(2*2**2+(k-2), k+6, "two triangles")
    eq(k+6-(k+2)**2/k, 2*(k-2)/k, "gap over continuous bound")
    require(integer_cost(4, 2) == 8 and integer_cost(5, 3) == 9, "small sizes")
    require(integer_cost(6, 4) == 10 and Q(6**2, 4) == 9, "dimension six")
    eq(3**2+k-1, k+8, "interval without singleton or planar triangle")
    eq((k-1)+2**2, k+3, "one dimension doubled")
    eq(k+3+(r+1)**2-r**2-(k+6), 2*(r-1), "interval with singleton")
    eq(Q(4**2, 2)+k-2, k+6, "planar six-direction start")
    eq(2*2**2+(n-4), n+4, "attaining polar radius")
    eq(2**2+(n-2), n+2, "adjacent cardinality")
    eq(3*2**2+(k-3), k+9, "next cardinality")
    # Exhaustion uses only the defect n-k, never a cutoff in n.
    def profiles(defect):
        return {(extra, singles, defect-2*extra-singles)
                for extra in range(defect//2+1)
                for singles in range(defect-2*extra+1)}
    require(profiles(0) == {(0, 0, 0)}, "maximum size")
    require(profiles(1) == {(0, 0, 1), (0, 1, 0)}, "one fewer")
    require(profiles(2) == {(0, 0, 2), (0, 1, 1), (0, 2, 0), (1, 0, 0)},
            "two fewer")
    outside = {(a, b, c) for a, b, c in profiles(3)
               if a+b > 1 and not (a+b == 2 and a == 0)}
    require(outside == {(0, 3, 0), (1, 1, 0)}, "next canonical types")


def lift_and_laws():
    r, L, w, u, v, b, H, G, t, z, a, x, y, p = variables("rLwuvbHGtzaxyp")
    # In a weighted sum of total weight one and mean a, the linear
    # residuals below vanish. What remains is a sum of squares.
    eq((u-a)**2, u*u-a*a-2*a*(u-a), "weighted variance")
    eq(1-(u*u+v*v)+v*v, 1-u*u, "orthogonal energy")
    eq((u+v)**2, u*u+v*v+2*u*v, "orthogonal increment after summing")
    eq((u-t*v)**2, u*u-2*t*u*v+t*t*v*v, "Cauchy-Schwarz square")
    eq(u*u*v*v+x*x*y*y+u*u*y*y+x*x*v*v-(u*v+x*y)**2,
       (u*y-v*x)**2, "two-coordinate Lagrange identity")
    eq(w*(L/w), L, "slack vertex")
    eq(w*(b-L/w), w*b-L, "weighted diagonal contact")
    eq(- (L-(r+1)*L), r*L, "sum of diagonal contacts")
    eq(r**2*L**2/(1-H)*(1-H), (r*L)**2, "squared increment")
    eq((-r)*(-1/r), 1, "off-diagonal contact")
    eq(1-(r+1), -r, "diagonal contact of a regular group")
    eq((1-t)**2, 1-2*t+t*t, "expected square of the slack")
    eq(r**2*(1+G)/(1-H)-r**2, r**2*(G+H)/(1-H), "centred excess")
    eq((u-L*v)**2, u*u-2*L*u*v+L*L*v*v, "conditional gain")
    # Explicit zero-slack instance. The increment is -1, not zero.
    b1, b2 = 1-Q(4, 5)*2, Q(1)
    require(Q(5, 8)*b1+Q(3, 8)*b2 == 0, "zero average slack")
    require(Q(3, 5)*(-1) == b1 and (-1)*(-1) == b2, "forced displacement")
    D, l = variables("Dl")
    M = D+l
    eq((a*t/D)*(1/t)*D, a, "cone volume times scaled normal and vertex sum")
    eq((1-p)**2*p+p*p*(1-p), p*(1-p), "indicator variance")
    eq(u*u-2*u*v+v*v, (u-v)**2, "projection residual square")
    # Tangent for X^(-1/2) at Y, writing X=x^2 and Y=y^2.
    eq(1/x-1/y+(x*x-y*y)/(2*y**3),
       (x-y)**2*(x+2*y)/(2*x*y**3), "both spectral Jensen steps")
    eq(M*(D-D**2/M), D*l, "indicator sum bound")
    eq(D**3/(D*l), D**2/l, "trace bound")
    P = D/M
    eq(P*(1-P), D*l/M**2, "Bessel equality scale")
    eq((D*l/M**2)*(l/D), (l/M)**2, "whitened coefficient squared")
    eq((1-P)/(l/M), 1, "tight scalar product")
    eq(-P/(l/M), -D/l, "omitted scalar product")
    eq((l/D)/(D*l/M**2), (M/D)**2, "frame scale squared")
    eq(M-l, D, "dimension of blockwise zero sums")
    eq((1+D/l)-1-D/l, 0, "one omission per block")
    eq(M/D*(1-1/(1+D/l)), 1, "Gram diagonal")
    eq(-M/D/(1+D/l), -l/D, "Gram off diagonal")
    eq(r**2/(1-H)*(1-H), r**2, "simplex fibre scaling")
    eq((r+1)*w/(r+1), w, "relation under replacement")
    eq(H+(1-H), 1, "unit length after replacement")
    eq((r+1)**2-r**2, 2*r+1, "squared gain for an added dimension")
    eq((y*y+z*z)-(y+z)**2/2, (y-z)**2/2, "two-block continuous lower bound")
    eq((u+r*v)**2, u*u+2*r*u*v+r*r*v*v, "blockwise equality square")
    # For a displacement with component u in the unit support direction
    # and perpendicular length v, a norm bound gives |u| <= epsilon.
    eq((u*u+v*v)-u*u, v*v, "support perturbation bound")
    eq((a+t)-(x+u), (a-x)+(t-u), "support maximum if x <= a and u <= t")
    eq(t*u**2+(1-t)*v**2-(t*u+(1-t)*v)**2, t*(1-t)*(u-v)**2,
       "convexity of a squared affine coordinate")
    eq(1+r*(-1/r), 0, "centred unit simplex Gram row")
    eq(-r*(-1/r), 1, "contact at the opposite polar vertex")
    eq(1-(-r), 1+r, "omitted slack of the opposite polar vertex")
    eq(y*y+(1-y*y)*u*u-1, (1-y*y)*(u*u-1), "unit norm in a new group")
    eq(((1-t)**2/(1-H))*r*r, (r*(1-t))**2/(1-H), "squared fibre radius")


def limits():
    k, e = variables("ke")
    half = Q(1, 2)
    # 0 < epsilon < 1/2. For both examples the other k-2 centres vanish.
    eq(1+(1+2)+(k-2), k+2, "interval family dimension")
    eq(2+k, k+2, "planar family dimension")
    eq(1+2+3+2*(k-2), 2*(k+2)-2, "interval family cardinality")
    eq(2+2*k, 2*(k+2)-2, "planar family cardinality")
    eq(1-(half**2+e**2), half+(half-e)*(half+e), "limit centre norm slack")
    require(0 < half**2 < 2*half**2 < 1, "uniform centre norm bound")
    a, b = variables("ab")
    positive(half*a+e*b, "first ungrouped coefficient")
    positive(e*a+half*b, "other ungrouped coefficient in the plane")
    eq(half**2-(1-half**2), -half, "limit pair inner product")
    eq(half**2+(1-half**2), 1, "limit pair unit norm")
    eq(1-2*half, 0, "limit triangle centroid")


def F(z):
    return 2/z+1/z**2


def planar(s):
    p, q, a, b, u, v, r, B, L, c, x, y = variables("pqabuvrBLcxy")
    delta = 1-r*r
    eq(1-delta, r*r, "Delta upper bound")
    eq((1-r)*(1+r), delta, "Delta positivity for -1 < rho < 1")
    # Apply the Gram matrix and its inverse to a general column.
    U, V = (u-r*v)/delta, (v-r*u)/delta
    eq(U+r*V, u, "inverse Gram first component")
    eq(V+r*U, v, "inverse Gram second component")
    def norm(u, v):
        return (u*u+v*v-2*r*u*v)/delta
    eq(u*U+v*V, norm(u, v), "norm in the plane")
    def d2(a, b, rho):
        return a*a+b*b+2*rho*a*b
    eq(d2(a, b, r)-(a-b)**2, 2*(1+r)*a*b, "difference of centre coordinates")
    eq((1+b)/a-1, (1-(a-b))/a, "q > 1")
    eq((1+a)/b-1, (1-(b-a))/b, "p > 1")
    def slack(u, v):
        return 1+a*u+b*v
    eq(slack(-q, 1), a*((1+b)/a-q), "B feasible by the minimum")
    eq(slack(1, -p), b*((1+a)/b-p), "C feasible by the minimum")
    eq((u+q)*(1+b)/q, 1+(1+b)*u/q+b*v+b*(1-v), "left rectangle edge")
    eq((v+p)*(1+a)/p, 1+a*u+(1+a)*v/p+a*(1-u), "bottom rectangle edge")
    eq(slack(u, v)-(1-q*(a+b)), a*(u+q)+b*(v+p)+b*(q-p),
       "rectangle redundancy with q >= p")
    eq(1-q*(a+b), q*(1/q-a-b), "redundancy threshold")
    # Single shared minimiser: positive intercepts a,b give a bounded triangle.
    Bweight, Cweight = (1-u)/(q+1), (1-v)/(p+1)
    Aweight = 1-Bweight-Cweight
    eq(Aweight-q*Bweight+Cweight, u, "triangle interpolation in u")
    eq(Aweight+Bweight-p*Cweight, v, "triangle interpolation in v")
    a0, b0 = (1+p)/(p*q-1), (1+q)/(p*q-1)
    eq(1+a0*u+b0*v,
       (1+a0+b0)*(1-(1-u)/(q+1)-(1-v)/(p+1)), "triangle third coordinate")
    eq((1+b0)/a0, q, "common minimiser q")
    eq((1+a0)/b0, p, "common minimiser p")
    positive((1+x)*(1+y)-1, "pq-1 for p=1+x and q=1+y")
    mb, mc = 1/(q+1), 1/(p+1)
    ma = (p*q-1)/((p+1)*(q+1))
    def mean(fn):
        return ma*fn(1, 1)+mb*fn(-q, 1)+mc*fn(1, -p)
    eq(ma+mb+mc, 1, "probabilities")
    eq(2*(ma+mb+mc)+1, 3, "total mass")
    eq(mean(lambda u, v: u), 0, "mean u")
    eq(mean(lambda u, v: v), 0, "mean v")
    eq(mean(lambda u, v: u*u), q, "u second moment")
    eq(mean(lambda u, v: v*v), p, "v second moment")
    eq(mean(lambda u, v: u*v), -1, "mixed moment")
    eq(mean(norm), (p+q+2*r)/delta, "expected norm")
    eq(norm(1, 1), 2/(1+r), "norm at A")
    eq(mean(slack), 1, "mean slack")
    eq(mean(lambda u, v: slack(u, v)**2), 1+q*a*a+p*b*b-2*a*b,
       "second moment of slack")
    eq(q*a*a+p*b*b-2*a*b, (q-1)*a*a+(p-1)*b*b+(a-b)**2,
       "nonnegative variance")
    # T >= (1+a+b)^2-1 >= 0, and T >= F(q) when a+b >= 1/q.
    n = 2*(1+q*a*a+p*b*b-2*a*b)+(1+a+b)**2
    d = d2(a, b, r)
    eq(n/(1-d)-3-((1+a+b)**2-1),
       (2*(q*a*a+p*b*b-2*a*b)+(2+(1+a+b)**2)*d)/(1-d),
       "baseline and third contribution")
    eq((1+a+b)**2-1, (a+b)*(2+a+b), "baseline")
    eq((1+a+b)**2-1-F(q), (a+b-1/q)*(2+a+b+1/q), "large third constraint")
    # Both selected groups. A zero cross coefficient is allowed.
    def endpoint(p, q, b, name):
        a = (1+b)/q
        second = 1+q*a*a+p*b*b-2*a*b
        eq(1-q*a+b, 0, name+" contact")
        eq(1+a+b, (1+1/q)*(1+b), name+" value at A")
        eq(second, 1+1/q+b*b*(p*q-1)/q, name+" second moment")
        N = 2*second+(1+a+b)**2
        K = 3+4/(q-1)
        remainder = (2*b*b*(p*q-1)/q+2*(q-1)*b/q+4*b*b+2*K*(1+r)*a*b)
        eq(N-K*(1-d2(a, b, r)), remainder, name+" full numerator difference")
        eq(N/(1-d2(a, b, r))-3-4/(q-1), remainder/(1-d2(a, b, r)),
           name+" excess with positive denominator")
    endpoint(p, q, b, "B")
    endpoint(q, p, a, "C")
    # Test the sign of the expanded numerators for p=1+x, q=1+y,
    # 1+rho=c. For b=0 both sides are exactly zero.
    positive(2*b*b*((1+x)*(1+y)-1)/(1+y)+2*y*b/(1+y)+4*b*b
             +2*(3+4/y)*c*(1+b)*b/(1+y), "positive endpoint remainder for b > 0")
    eq(2*mean(norm)+norm(1, 1),
       4/(1-r)+2/(1+r)+2*(p+q-2)/delta, "separate the norm terms")
    eq(2*(p+q-2)/delta-2*(p+q-2), 2*(p+q-2)*r*r/delta, "discard Delta")
    eq(4/(1-r)+2/(1+r)-(3+2*B),
       (2*(1+r)-B*(1-r))**2/(2*delta), "two reciprocals", {"B": 2})
    eq((2+B)**2/2, 3+2*B, "Cauchy constant", {"B": 2})
    # Recover the tangent, radicals, floor and margins from the TeX source.
    top, bot = unique(s, r"tangent to \$F\$ at \$(\d+)/(\d+)\$")
    point = Q(top, bot)
    require(point > 1, "point on the intended interval")
    slope = -2/point**2-2/point**3
    intercept = F(point)-slope*(point-1)
    m, n, h, j = unique(s, r"F\(q\)-\\frac\{(\d+)\}\{(\d+)\}\+\\frac\{(\d+)\}\{(\d+)\}\(q-1\)")
    require((Q(m, n), Q(h, j)) == (intercept, -slope), "printed tangent coefficients")
    eq(F(q).diff("q"), -2/q**2-2/q**3, "derivative of F")
    eq(F(q)-intercept-slope*(q-1), (2*q-5)**2*(14*q+5)/(125*q**2), "tangent residual")
    positive((14*(1+x)+5)/(125*(1+x)**2), "positive factor of the tangent square")
    coeff = 2+slope
    z, w = unique(s, r"2-56/125=(\d+)/(\d+)")
    require(coeff > 0 and Q(z, w) == coeff, "printed linear coefficient")
    eq(2*x+4/x-4*B, (B*x-2)**2/x, "p square", {"B": 2})
    eq(coeff*y+4/y-4*L, (L*y-2)**2/y, "q square", {"L": coeff})
    z, w, j, h, u, v = unique(s, r"\\sqrt2>(\d+)/(\d+)\$ and \$\\sqrt\{(\d+)/(\d+)\}>(\d+)/(\d+)")
    lo, low = Q(z, w), Q(u, v)
    require(0 < lo and lo**2 < 2, "first lower radical")
    require(0 < low and low**2 < Q(j, h) == coeff, "second lower radical")
    floor = 3+6*lo+4*low+intercept
    m, n, goal = unique(s, r">\\frac\{(\d+)\}\{(\d+)\}>(\d+) \.")
    require(floor == Q(m, n) and floor > goal == 3*6, "strict rational floor")
    require(floor-goal == Q(13, 250), "strict planar margin")
    return intercept, coeff, lo, low


def unequal(s, intercept, coeff, lo, low):
    p, q, a, b, y, w, u, v, B, L = variables("pqabywuvBL")
    eq(4/(p-1)-4/(q-1), 4*(q-p)/((p-1)*(q-1)), "first two coefficients")
    eq(4/(q-1)-F(q), (2*q**2+q+1)/(q**2*(q-1)), "second and third")
    positive((2*(1+u)**2+(1+u)+1)/((1+u)**2*u), "second strictly larger")
    eq(b*b-a*a, (b-a)*(a+b), "weight loss")
    A = [4/(p-1), 4/(q-1), F(q)]
    target = a*a*A[0]+b*b*(A[1]+A[2])
    for i in range(3):
        eq(b*b*sum(A)-(b*b-a*a)*A[i]-target, (b*b-a*a)*(A[0]-A[i]),
           "largest possible loss for position "+str(i+1))
    eq(b*b*sum(A)-target, (b*b-a*a)*A[0], "minimum outside the chosen triple")
    eq((w*F(1+w*y)).diff("w"), (3+w*y)/(1+w*y)**3, "scaling derivative")
    positive((3+w*y)/(1+w*y)**3, "strict monotonicity")
    eq(2*b*y+4*b*b/(b*y)+b*b*F(1+b*y), b*(2*y+4/y+b*F(1+b*y)), "scaling")
    eq(2*u+4*a*a/u-4*B*a, (B*u-2*a)**2/u, "scaled p square", {"B": 2})
    eq(b*(coeff*y+4/y+intercept)-b*(4*L+intercept),
       b*(L*y-2)**2/y, "scaled q square", {"L": coeff})
    t, j, k, den = unique(s, r"\\frac\{(\d+)\+(\d+)\(\\alpha-1\)\+(\d+)\(\\beta-\\alpha\)\}\{(\d+)\}")
    margin = 3+2*lo+4*lo*a+(4*low+intercept)*b-6-6*a-6*b
    eq(margin, (t+j*(a-1)+k*(b-a))/den, "printed unequal-size margin")
    require(min(t, j, k, den) > 0, "margin positive also at a=b=1")
    eq(3*((a+1)**2+(b+1)**2-a*a-b*b), 6+6*a+6*b, "two distinct increments")


def example(s):
    # Reconstruct the polygon and every fibre corner count using fractions.
    block = s.split("(a_i,b_i)=", 1)[1].split(r"\]", 1)[0]
    pairs = [(Q(a), Q(b)) for a, b in re.findall(r"\(([\d/]+),([\d/]+)\)", block)]
    require(pairs == [(Q(1,2), 0), (Q(2,5), Q(1,4)),
                      (Q(1,4), Q(2,5)), (0, Q(1,2))], "centre list")
    require(all(a >= 0 and b >= 0 and a*a+b*b < 1 for a, b in pairs),
            "allowable centre norms and signs")
    for column in zip(*pairs):
        require(sum(column) > 0 and sum(x > 0 for x in column) >= 2,
                "axis needed and row off the rays")
    q = min((1+b)/a for a, b in pairs if a)
    p = min((1+a)/b for a, b in pairs if b)
    require(p == q == 2, "example p and q")
    require(pairs[1][0]+pairs[1][1] >= 1/q, "third inequality")
    # Half-planes au+bv >= -1.
    rows = [(Q(-1), Q(0)), (Q(0), Q(-1))] + pairs
    require([tuple(20*t for t in pair) for pair in pairs[1:3]] == [(8,5),(5,8)],
            "scaled faces")
    vertices = set()
    for (a, b), (c, d) in combinations(rows, 2):
        det = a*d-b*c
        if det:
            u, v = (b-d)/det, (c-a)/det
            if all(1+i*u+j*v >= 0 for i, j in rows):
                vertices.add((u, v))
    table = s.split(r"\begin{tabular}", 1)[1].split(r"\end{tabular}", 1)[0]
    entries = re.findall(r"\(([-\d/]+),([-\d/]+)\)\$ & \$(\d+)\$ & \$([\d/]+)\$", table)
    printed = {(Q(u), Q(v)): (int(number), Q(value)) for u, v, number, value in entries}
    require(len(entries) == len(printed) == 6 and set(printed) == vertices,
            "entire vertex table")
    for a, b in rows:
        require(sum(1+a*u+b*v == 0 for u, v in vertices) == 2,
                "each of the six inequalities cuts out an edge")
    for (u, v), (count, value) in printed.items():
        active = sum(1+a*u+b*v == 0 for a, b in pairs)
        require(count == 2**(4-active), "fibre cardinality")
        val = u*u+v*v+sum((1+a*u+b*v)**2/(1-a*a-b*b) for a, b in pairs)
        require(val == value and val > 0, "printed example objective")
    top, bot = unique(s, r"R\(U\^\*\)\^2=(\d+)/(\d+)")
    require(max(v for c, v in printed.values()) == Q(top, bot) > 10,
            "example squared radius and strict bound")
    require(sum(c for c, v in printed.values()) == 44, "number of polar vertices")
    A, B, C = (printed[x][1] for x in ((1, 1), (-q, 1), (1, -p)))
    average = A+(B-A)/(q+1)+(C-A)/(p+1)
    require(3*(Q(top, bot)-4) >= 2*average+A-3*4 > Q(4513, 250),
            "example three-atom bound")
    # The two excess dimensions sit together or separately.
    require(max(4*2**3, 3*3*2*2) == 36 < 44, "ordered product obstruction")
    require(2+4 == 6 and 2+4*2 == 10 and 10-6 == 4, "example dimensions")


def run():
    raw, s = read_text()
    dimensions()
    lift_and_laws()
    unequal(s, *planar(s))
    limits()
    example(s)
    source_agreement(raw)
    print("PASS -", N, "exact assertions and source agreement")


if __name__ == "__main__":
    try:
        run()
    except (ValueError, ArithmeticError, IndexError, OSError) as exc:
        print("FAIL -", exc, file=sys.stderr)
        sys.exit(1)
