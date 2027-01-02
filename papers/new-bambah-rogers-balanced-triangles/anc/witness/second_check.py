"""A second exact check of the list in triangles.json. It shares no code with witness.py and uses other tests.

The polygon C_delta is rebuilt from the eighteen points of equation (3.2). An ordered pair of these points spans
a side if all other points lie strictly to the left of it. For the fit of a triangle the program looks for a
shift (x, y) that satisfies the inequalities of all sides. It pairs every upper bound for y with every lower
bound, takes the midpoint of the interval that remains for x and then the midpoint of the interval that remains
for y. The shift found in this way is inserted in all 54 inequalities for the three vertices and the 18 sides.
Denominators are cleared first, so that the comparisons are made between integers.

The program also inverts equation (3.3) at every vertex. It confirms that the triangles have the form p(s, r)
for the sign + and -p(s, r) for the sign -, the number of triangles at each node, the distance of s from its node
and the statement of Section 6.2 on the heights r. Three controls follow in which the tests have to fail.

Usage: python3 second_check.py [triangles.json]. Python 3.9 or later with assertions enabled.
"""
import json
import math
import sys
from collections import Counter
from fractions import Fraction as Q

DELTA, ETA = Q(1, 10**32), Q(1, 32)
MOVE = Q(1, 10**50)                      # used in the second control
B = ((1, 0), (0, 1), (-1, -1))
TWICE_U = ((0, 5, 12), (0, 1, 8), (0, 1, 4))
MAIN = [(0, 0, 0), (0, 1, 1), (1, 1, 2), (2, 2, 2)]
OTHER = [(1, 0, 0), (2, 2, 1), (0, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 1), (1, 2, 2)]


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def det(p, q):
    return p[0]*q[1]-p[1]*q[0]


T = [sub(B[i-2], B[i-1]) for i in range(3)]


def height(a, i, k, eta):
    "The value f_i^a(k) at a node k."
    return -Q(TWICE_U[i][k], 2)+a*eta*(1+2*min(k, 1), -2*k, 0)[i]


def points(eta):
    "The eighteen points of equation (3.2)."
    return [tuple(a*((1+Q(3, 2)*DELTA**2*height(a, i, k, eta))*B[i][j]+DELTA*k*T[i][j]) for j in range(2))
            for a in (-1, 1) for i in range(3) for k in range(3)]


def integral(row, scale):
    return tuple((x.numerator*(scale//x.denominator), y.numerator*(scale//y.denominator)) for x, y in row)


def sides(eta, scale):
    "Triples (a, b, c) such that the scaled polygon is given by a*x+b*y <= c."
    pts = integral(points(eta), scale)
    found, incidences = [], Counter()
    for p in pts:
        for q in pts:
            if p == q:
                continue
            v = sub(q, p)
            if all(det(v, sub(z, p)) > 0 for z in pts if z != p and z != q):
                g = math.gcd(*v)
                a, b = v[1]//g, -v[0]//g
                found.append((a, b, a*p[0]+b*p[1]))
                incidences.update((p, q))
    assert len(set(pts)) == len(found) == 18 and all(incidences[z] == 2 for z in pts)
    return found


def fits(tri, halfplanes):
    upper, lower, strip = [], [], []     # bounds a*x+b*y <= c with b > 0, with b < 0, and a*x <= c
    for a, b, c in halfplanes:
        room = c-max(a*u+b*v for u, v in tri)
        if b > 0:
            upper.append((a, b, room))
        elif b < 0:
            lower.append((a, b, room))
        else:
            strip.append((a, room))
    for a, b, c in upper:
        for h, k, l in lower:
            strip.append((b*h-k*a, b*l-k*c))
    left = right = None                  # fractions as pairs with positive denominators
    for a, c in strip:
        if a > 0:
            if right is None or right[0]*a > c*right[1]:
                right = (c, a)
        elif a < 0:
            if left is None or left[0]*a > c*left[1]:
                left = (-c, -a)
        elif c < 0:
            return False
    if left[0]*right[1] > right[0]*left[1]:
        return False
    x = (Q(*left)+Q(*right))/2
    num, den = x.numerator, x.denominator
    y0 = max(Q(c*den-a*num, b) for a, b, c in lower)
    y1 = min(Q(c*den-a*num, b) for a, b, c in upper)
    assert y0 <= y1
    y = (y0+y1)/(2*den)
    m = math.lcm(den, y.denominator)
    sx, sy = int(x*m), int(y*m)
    assert all(a*(m*u+sx)+b*(m*v+sy) <= m*c for u, v in tri for a, b, c in halfplanes)
    return True


def audit(tris, halfplanes, scale):
    "The number of triangles which do not fit, the number of edges without a partner, and the mean of D."
    areas = [det(sub(t[1], t[0]), sub(t[2], t[0])) for t in tris]
    assert min(areas) > 0
    edges = Counter(sub(t[j], t[j-1]) for t in tris for j in range(3))
    single = sum(max(0, n-edges[-e[0], -e[1]]) for e, n in edges.items())
    misfit = sum(not fits(t, halfplanes) for t in tris)
    print('  triangles', len(tris), 'different directed edges', len(edges), 'not fitting', misfit,
          'edges without a partner', single)
    return misfit, single, Q(sum(areas), 3*len(tris)*scale**2)


def profile(a, s):
    "F_a(s), by linear interpolation between the nodes."
    total = Q(0)
    for i, z in enumerate(s):
        k = min(1, int(z))
        total += (k+1-z)*height(a, i, k, ETA)+(z-k)*height(a, i, k+1, ETA)
    return total


def shapes(tris):
    "Inverts equation (3.3) and checks the description of the list in Section 6.2."
    count, far, above = Counter(), Q(0), []
    for t in tris:
        a = 1 if t[0][0] > 0 else -1
        radial = {a*det(t[i], T[i])/2 for i in range(3)}
        assert len(radial) == 1
        radial = radial.pop()
        r = 2*(radial-1)/DELTA**2
        s = [a*det(B[i], t[i])/(2*DELTA) for i in range(3)]
        assert all(0 <= z <= 2 for z in s)
        area = det(sub(t[1], t[0]), sub(t[2], t[0]))/3
        assert area == radial**2+DELTA**2*(s[0]*s[1]+s[1]*s[2]+s[2]*s[0])
        node = tuple(round(z) for z in s)
        count[a, node] += 1
        far = max(far, max(abs(z-k) for z, k in zip(s, node))/DELTA)
        if node in MAIN:
            above.append(r-profile(a, s)+Q(1, 1000))
    assert count == Counter({(a, k): 601 if k in MAIN else 1 for a in (1, -1) for k in MAIN+OTHER})
    assert far < 240 and len(above) == 4808 and min(above) > Q(99, 100000)
    print('for each sign 601 triangles at each of the 4 main nodes and 1 at each of the 7 other nodes')
    print('largest distance of a coordinate of s from its node:', far, 'times delta')
    print('at the main nodes r exceeds the bound (3.7) by more than 0.00099')


def main(name):
    with open(name) as f:
        data = json.load(f)
    assert Q(data['delta']) == DELTA and Q(data['eta']) == ETA
    tris = [tuple((Q(x), Q(y)) for x, y in t) for t in data['triangles']]
    assert len(tris) == 4822 and all(len(t) == 3 for t in tris)
    scale = MOVE.denominator
    for row in tris+[points(ETA), points(Q(0))]:
        for x, y in row:
            scale = math.lcm(scale, x.denominator, y.denominator)
    scaled = [integral(t, scale) for t in tris]
    print('second check, the list')
    misfit, single, mean = audit(scaled, sides(ETA, scale), scale)
    assert misfit == single == 0
    maximum = 1-DELTA**2/32+DELTA**3/32+Q(381, 2048)*DELTA**4
    assert mean > 1-Q(21, 1000)*DELTA**2 > 1-Q(30, 1000)*DELTA**2 > maximum
    print('  (1 - mean D)/delta^2 = %.12f' % float((1-mean)/DELTA**2))
    shapes(tris)
    print('PASS the list is balanced, fits and beats 2M/3')
    print('control, one triangle removed')
    assert audit(scaled[1:], sides(ETA, scale), scale)[:2] == (0, 3)
    print('control, first vertex moved by (10^-50, 0)')
    first = list(scaled[0])
    first[0] = (first[0][0]+int(scale*MOVE), first[0][1])
    assert audit([first]+scaled[1:], sides(ETA, scale), scale)[:2] == (1, 4)
    print('control, polygon with eta = 0')
    assert audit(scaled, sides(Q(0), scale), scale)[:2] == (2404, 0)
    print('PASS controls')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    main(sys.argv[1] if len(sys.argv) > 1 else 'triangles.json')
