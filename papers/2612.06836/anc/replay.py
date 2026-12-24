"""Exact auxiliary calculations for The simplex bound for coverings of the three-sphere.

Run with python3 -I -B anc/replay.py. Only the standard library is used.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, isqrt


def bounds(name, lower, upper, digits):
    """Enclose a positive interval in a single decimal bin."""
    scale = 10**digits
    m = (lower * scale) // 1
    assert 0 < lower <= upper < Q(m + 1, scale)
    print(f"{name} in [{m // scale}.{m % scale:0{digits}d}, "
          f"{(m+1) // scale}.{(m+1) % scale:0{digits}d})")


def series(x, kind):
    """Even and odd partial sums for 0 < x <= 1."""
    assert 0 < x <= 1 and kind in {"cos", "sin", "atan"}
    total = Q(0)
    for j in range(24):
        power = 2*j + (kind != "cos")
        denominator = power if kind == "atan" else factorial(power)
        term = (-1)**j * x**power / denominator
        total += term
    return total, total - term


def constants():
    # Bounds for pi from the angle addition formula and from Machin.
    pi_upper = 4 * sum((-1)**i * (Q(1, 2)**(2*i+1) + Q(1, 3)**(2*i+1))
                       / (2*i+1) for i in range(5))
    assert pi_upper < Q("3.142") and Q("3.142")**2 < Q(800, 81)
    a, b = series(Q(1, 5), "atan")
    c, d = series(Q(1, 239), "atan")
    pi_lo, pi_hi = 16*a - 4*d, 16*b - 4*c
    assert pi_lo < pi_hi < pi_upper

    # cos(2 r) = (3 sqrt(5) - 1) / 8
    n = 10**32
    root = Q(isqrt(5*n*n), n)
    assert root**2 < 5 < (root + Q(1, n))**2
    c_lo = (3*root - 1) / 8
    c_hi = c_lo + Q(3, 8*n)
    assert 0 < (1 - c_hi)/2 < (1 - c_lo)/2 < Q(3, 20)

    lo, hi = Q(0), Q(1)
    assert series(hi, "cos")[1] < c_lo < c_hi < 1
    for _ in range(82):
        mid = (lo + hi) / 2
        a, b = series(mid, "cos")
        if a > c_hi:
            lo = mid
        elif b < c_lo:
            hi = mid
        else:
            break
    assert 0 < hi - lo < Q(1, 10**22)
    bounds("r_600", lo/2, hi/2, 15)
    bounds("2 r_600", lo, hi, 15)
    # sin increases on this interval
    density_lo = 60 * (lo - series(hi, "sin")[1]) / pi_hi
    density_hi = 60 * (hi - series(lo, "sin")[0]) / pi_lo
    bounds("Density at 120 centres", density_lo, density_hi, 15)


def trig_polynomial(x, degree):
    """Cosine for even degree, sine for odd degree."""
    assert 0 < x < Q(5, 4)
    return sum((-1)**(j//2) * x**j / factorial(j)
               for j in range(degree % 2, degree+1, 2))


def euclidean_count():
    """Rational bounds from the Euclidean constant in Section 11."""
    r3 = Q("1.7320508075")
    r5 = Q("2.2360679774")
    step = Q(1, 10**10)
    assert r3**2 < 3 < (r3 + step)**2
    assert r5**2 < 5 < (r5 + step)**2

    w = Q("0.776279030")
    theta = Q("1.230959417")
    pi = Q("3.141592653")
    eps = Q(1, 10**9)
    # Each target lies between the cosines at the angle endpoints.
    for x, y, low, high in (
        (w, w+eps, (3*r5-1)/8, (3*(r5+step)-1)/8),
        (theta, theta+eps, Q(1, 3), Q(1, 3)),
        (pi/3, (pi+eps)/3, Q(1, 2), Q(1, 2)),
    ):
        assert trig_polynomial(x, 14) > high >= low > trig_polynomial(y, 16)

    sin_lo = trig_polynomial(w, 15)
    sin_hi = trig_polynomial(w+eps, 13)
    de_lo = 3*r3*(3*theta-(pi+eps))/2
    de_hi = 3*(r3+step)*(3*(theta+eps)-pi)/2
    assert 0 < sin_lo < sin_hi < w and 0 < de_lo < de_hi
    lower = 2*pi*de_lo/(w+eps-sin_lo)
    upper = 2*(pi+eps)*de_hi/(w-sin_hi)
    assert Q("118.9599") < lower < upper < Q("118.9600")
    bounds("Count from the Euclidean constant", lower, upper, 4)


# Twice each coordinate is stored as (a, b) for a + b phi, phi^2 = 1 + phi.
def vertices():
    zero = (0, 0)
    points = set()
    for i in range(4):
        for sign in (-2, 2):
            points.add(tuple((sign, 0) if j == i else zero for j in range(4)))
    for signs in product((-1, 1), repeat=4):
        points.add(tuple((d, 0) for d in signs))
    for perm in permutations(range(4)):
        if sum(i > j for i, j in combinations(perm, 2)) % 2:
            continue
        for a, b, c in product((-1, 1), repeat=3):
            v = (zero, (a, 0), (0, b), (-c, c))
            points.add(tuple(v[j] for j in perm))
    assert len(points) == 120
    assert all(tuple((-a, -b) for a, b in v) in points for v in points)
    return sorted(points)


def dot4(p, q):
    """Four times the scalar product, in the same quadratic ring."""
    r = t = 0
    for (a, b), (c, d) in zip(p, q):
        r += a*c + b*d
        t += a*d + b*c + b*d
    return r, t


def incidence():
    points = vertices()
    assert all(dot4(p, p) == (4, 0) for p in points)
    products = Counter(dot4(p, q) for p, q in combinations(points, 2))
    assert set(products) == {
        (-4, 0), (-2, 0), (2, 0), (0, 0), (0, 2), (0, -2), (-2, 2), (2, -2)
    }
    # The largest value is 2 phi. Every four-clique exposes a facet by
    # summing the four vertices, as in Section 9.
    graph = [{j for j, q in enumerate(points) if dot4(p, q) == (0, 2)}
             for p in points]
    assert all(len(row) == 12 for row in graph)
    cells = []
    for i, row in enumerate(graph):
        for j, k, l in combinations(sorted(v for v in row if v > i), 3):
            if k in graph[j] and l in graph[j] and l in graph[k]:
                cells.append((i, j, k, l))
    counts = []
    for k, degree in enumerate((20, 5, 2, 1), start=1):
        freq = Counter(face for cell in cells for face in combinations(cell, k))
        assert set(freq.values()) == {degree}
        counts.append(len(freq))
    assert products[0, 2] == 720
    assert counts == [120, 720, 1200, 600]
    print("600-cell face numbers", *counts)


def moment(vertices):
    """Moment of barycentric coordinates on a tetrahedron."""
    n = 4
    counts = Counter(vertices)
    numerator = factorial(n - 1)
    for power in counts.values():
        numerator *= factorial(power)
    return Q(numerator, factorial(n - 1 + len(vertices)))


def moments():
    # Equality of homogeneous quadratic forms on the hyperplane of
    # zero edge sum follows from their values on basis vectors and pair sums.
    edges = list(combinations(range(4), 2))
    for k in (1, 2):
        for subset in combinations(range(5), k):
            e = [int(i in subset) for i in range(5)] + [-k]
            rows = [[w for w, pair in zip(e, edges) if i in pair] for i in range(4)]
            u = sum(w*w for w in e)
            v = sum(sum(row)**2 for row in rows)
            ex2 = sum(4*w*z*moment(a+b)
                      for w, a in zip(e, edges) for z, b in zip(e, edges))
            ez2 = sum(Q(w*z*(1 + (i == j)), 48)
                      for row in rows for i, w in enumerate(row)
                      for j, z in enumerate(row))
            assert ex2 == Q(u+v, 210)
            assert ez2 == Q(2*u+v, 48)
    s = Q(3, 20)
    assert Q(4, 3)**2 * (1-s) > Q(3, 2)
    assert Q(3, 2)**5 * Q(3, 8)**5 == Q(243, 1024)**2
    assert Q(24, 35)*s/(1-s)**4 < Q(243, 1024)
    print("Simplex moments and small-cap constants agree")


def algebra():
    # A polynomial of degree at most d in each variable vanishing on the
    # full product of d+1 distinct values per variable is identically zero.
    # Opposite edge differences in (8), total degree at most three.
    for a, b, c, ap, bp, cp in product(range(4), repeat=6):
        b1, b2, b3, b4 = a+b+c, a+bp+cp, ap+b+cp, ap+bp+c
        n = b2*b*c + b1*bp*cp - b4*b*cp - b3*bp*c
        assert n == a*(b*c+bp*cp) - ap*(b*cp+bp*c)
        assert a*b3*b4 - ap*b1*b2 == n + (a-ap)*(b*bp+c*cp-a*ap)
        assert 2*n == (a-ap)*(b+bp)*(c+cp) + (a+ap)*(b-bp)*(c-cp)

    # Reductions in (12)-(13), treating the product pq as an indeterminate.
    # Each side has degree at most four in any variable.
    for x, y, h in product(map(Q, range(5)), repeat=3):
        s = (x+2*y)/4
        p2, q2 = x*(2-x), y*(2-y)
        u, w = s-y*y/2, s-x*y/2
        p = (1-x)*u + y*p2/2
        q = (1-y)*w + (y-x/2)*q2
        pq = y*(2-x) + (x-y)*h
        b = (w*(2-x-y) + y*(p2+pq)/2)/2
        assert p2*q2 - y*y*(2-x)**2 == 2*y*(2-x)*(x-y)
        assert 8*(b-p) == (x-y)*(4*x*y+x-6*y+2*y*h)
        assert 8*(b-q) == (x-y)*(10*y-8*y*y-x+2*y*h)
        assert 14*y-8*y*y-(2*y+1)*(4-2*y) == -4*(y-1)**2
    print("Opposite edges and second variation identities agree")


def density():
    # After clearing denominators the degree is at most six. The inputs
    # here are interpolation nodes for the polynomial identities.
    for g in range(7):
        s = 1-g
        u, v = 1+2*g, 1+8*g
        p, d = 64*g*g-20*g-17, 128*g-20
        z = 2+g+4*g*g+128*g**3
        zg = 1+8*g+384*g*g
        assert p == v*u-16*s*u-2*s*v
        assert z == g*(p+4*v*u-4*v*s) + 2*s*v*u
        numerator = (z*(16*g*u*d + 2*g*v*d + 3*u*v*d + 256*g*u*v)
                     - 2*g*u*v*d*(zg+g*d))
        assert numerator == 95232*g**4+47424*g**3+12672*g*g-660*g-120
    assert Q(1, 3) < 2*Q(5, 12)**2
    assert Q(5, 32) > Q(1, 7)
    assert 7*660 + 49*120 < 12672
    print("Regular density polynomial and rational inequalities agree")


if __name__ == "__main__":
    constants()
    euclidean_count()
    incidence()
    moments()
    algebra()
    density()
