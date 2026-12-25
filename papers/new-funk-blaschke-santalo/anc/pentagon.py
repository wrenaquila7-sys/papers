"""Exact sign certificate for the pentagon in the remark on the means in Section 4 of
"Entropic transport and the Blaschke-Santalo inequality in Funk geometry" (W. Aquila,
December 2026). Python 3, standard library only.

K is the pentagon with vertices (1,-2), (3,2), (0,3), (-3,2), (-1,-2), translated so that
its centroid is the origin, and r = 1/2. In dimension two the first-moment identity of
Section 4 reads
    J m_X / sqrt(pi/2) = 6 * integral over K x K^o of x (1 - r x.y)^(-4) dx dy.
For oriented edges p(s), q(t) of K and K^o, integrating the two radial variables gives
det(p0,p1) det(q0,q1) times the integral of p(s)/(1 - r p(s).q(t))^2 ds dt. Integrating t
gives a product of two linear denominators in s. The code encloses the remaining integral
using rational partial fractions and the atanh series with a geometric tail bound. Only
the final display uses floats.
"""
from fractions import Fraction as F


def edges(p):
    return zip(p, p[1:] + p[:1])


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def dot(p, q):
    return p[0]*q[0] + p[1]*q[1]


def centroid(poly):
    mass = sum(det(p, q) for p, q in edges(poly))
    return tuple(sum(det(p, q)*(p[i]+q[i]) for p, q in edges(poly))/(3*mass)
                 for i in range(2))


def polar(poly):
    out = [((q[1]-p[1])/det(p,q), (p[0]-q[0])/det(p,q))
           for p, q in edges(poly)]
    assert all(det(p,q) > 0 for p, q in edges(poly))
    assert all(dot(p,q) <= 1 for p in poly for q in out)
    return out


def log_bounds(t, terms=32):
    # Return midpoint and rigorous error radius for log(t).
    assert t > 0
    z = (t-1)/(t+1)
    value = 2*sum(z**k/k for k in range(1, 2*terms, 2))
    k = 2*terms+1
    return value, 2*abs(z)**k/(k*(1-z*z))


def linear(a, b):
    if b == 0:
        return 1/a, F(0)
    v, w = log_bounds((a+b)/a)
    return v/b, w/abs(b)


def integrate(y, dy, a, b, c, d):
    # Integral on [0,1] of (y+dy*s) / ((a+b*s)*(c+d*s)).
    den = a*d-b*c
    if den:
        p, q = (a*dy-b*y)/den, (d*y-c*dy)/den
        l1, e1 = linear(a,b)
        l2, e2 = linear(c,d)
        return p*l1+q*l2, abs(p)*e1+abs(q)*e2
    if b == 0:
        return (y+dy/2)/(a*c), F(0)
    l, e = log_bounds((a+b)/a)
    return ((a/c)*(y/(a*(a+b)) + dy*(l-b/(a+b))/b**2),
            (a/c)*abs(dy)*e/b**2)


def vertical(poly, dual, r):
    val = err = F(0)
    for p, p1 in edges(poly):
        for q, q1 in edges(dual):
            a, c = 1-r*dot(p,q), 1-r*dot(p,q1)
            b, d = 1-r*dot(p1,q)-a, 1-r*dot(p1,q1)-c
            v, e = integrate(p[1],p1[1]-p[1],a,b,c,d)
            wt = det(p,p1)*det(q,q1)
            assert wt > 0
            val += wt*v
            err += wt*e
    return val, err


if __name__ == "__main__":
    raw = [(F(x), F(y)) for x,y in [(1,-2),(3,2),(0,3),(-3,2),(-1,-2)]]
    cx, cy = centroid(raw)
    assert (cx,cy) == (0,F(37,57))
    P = [(x-cx,y-cy) for x,y in raw]
    Q = polar(P)
    assert centroid(P) == (0,0)
    assert all((-x,y) in P for x,y in P)  # Horizontal means are zero.
    x, ex = vertical(P,Q,F(1,2))
    y, ey = vertical(Q,P,F(1,2))
    assert F(-310,1000) < x-ex <= x+ex < F(-309,1000)
    assert F(50,1000) < y-ey <= y+ey < F(51,1000)
    print("J m_X[vertical]/sqrt(pi/2) in (-0.310,-0.309), approx %.12f" % x)
    print("J m_Y[vertical]/sqrt(pi/2) in (0.050,0.051), approx %.12f" % y)
    print("Exact rational enclosures confirm negative dot product.")
