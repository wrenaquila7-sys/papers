"""Exact check of an explicit balanced list for the 18-gon C_delta of equation (3.2) at delta = 10^-32.

The file triangles.json contains 4822 triangles with rational vertices, each to be counted once.
Using rational arithmetic only, this program checks that
  (1) every triangle is positively oriented and has a translate contained in C_delta,
  (2) every directed edge vector of the list occurs exactly as often as its negative,
  (3) the mean of D = (2/3) area over the list exceeds 1 - 0.030 delta^2, the upper bound for 2M/3 in
      Theorem 3.1, and the exact value of 2M/3 in Theorem 6.1.
Two controls follow in which the same tests have to fail. Run with Python 3 and assertions enabled.
"""
import json, sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

B = [(1, 0), (0, 1), (-1, -1)]
T = [(B[(i+1) % 3][0]-B[(i+2) % 3][0], B[(i+1) % 3][1]-B[(i+2) % 3][1]) for i in range(3)]
U = [[F(0), F(5, 2), F(6)], [F(0), F(1, 2), F(4)], [F(0), F(1, 2), F(2)]]   # values of U_i at 0, 1, 2
G = [[1, 3, 3], [0, -2, -4], [0, 0, 0]]                                      # values of g_i at 0, 1, 2

def cross(o, p, q):
    return (p[0]-o[0])*(q[1]-o[1])-(p[1]-o[1])*(q[0]-o[0])

def polygon(delta, eta):
    "The sides of C_delta as pairs (n, h), where the polygon is the set of x with n.x <= h."
    pts = []
    for a in (1, -1):
        for i in range(3):
            for k in range(3):
                radial = 1+F(3, 2)*delta**2*(-U[i][k]+a*eta*G[i][k])
                pts.append(tuple(a*(radial*B[i][j]+delta*k*T[i][j]) for j in (0, 1)))
    pts.sort()
    lower, upper = [], []
    for chain, seq in ((lower, pts), (upper, pts[::-1])):
        for p in seq:
            while len(chain) > 1 and cross(chain[-2], chain[-1], p) <= 0:
                chain.pop()
            chain.append(p)
    hull = lower[:-1]+upper[:-1]
    sides = []
    for p, q in zip(hull, hull[1:]+hull[:1]):
        n = (q[1]-p[1], p[0]-q[0])
        sides.append((n, n[0]*p[0]+n[1]*p[1]))
    return sides

def fits(tri, sides):
    """Is there a translation z with n.(x+z) <= h for all vertices x and all sides? The admissible z form a
    bounded polygon, which is nonempty if and only if two of its boundary lines meet in an admissible point."""
    con = [(n, h-max(n[0]*x[0]+n[1]*x[1] for x in tri)) for n, h in sides]
    for (n, c), (m, e) in combinations(con, 2):
        det = n[0]*m[1]-n[1]*m[0]
        if det:
            z = ((c*m[1]-e*n[1])/det, (n[0]*e-m[0]*c)/det)
            if all(w[0]*z[0]+w[1]*z[1] <= b for w, b in con):
                return True
    return False

def unbalanced(tris):
    "The number of directed edge vectors which do not occur as often as their negatives."
    count = Counter()
    for t in tris:
        for i in range(3):
            count[t[(i+1) % 3][0]-t[i][0], t[(i+1) % 3][1]-t[i][1]] += 1
    return sum(1 for e in count if count[e] != count.get((-e[0], -e[1]), 0))

def main(name):
    with open(name) as f:
        data = json.load(f)
    delta, eta = F(data['delta']), F(data['eta'])
    assert delta == F(1, 10**32) and eta == F(1, 32)
    tris = [[tuple(F(c) for c in v) for v in t] for t in data['triangles']]
    sides = polygon(delta, eta)
    assert len(tris) == 4822 and len(sides) == 18
    areas = [cross(*t)/3 for t in tris]                 # D = 2/3 of the area
    assert min(areas) > 0
    misfit = sum(not fits(t, sides) for t in tris)
    odd = unbalanced(tris)
    mean = sum(areas)/len(tris)
    maximum = 1-delta**2/32+delta**3/32+F(381, 2048)*delta**4
    print('triangles', len(tris), 'sides', len(sides), 'not fitting', misfit, 'unbalanced edge vectors', odd)
    print('(mean D - 1)/delta^2 = %.12f' % float((mean-1)/delta**2))
    assert misfit == 0 and odd == 0
    assert mean > 1-F(30, 1000)*delta**2 > maximum
    print('PASS the list is balanced, fits and beats 2M/3')
    symmetric = polygon(delta, F(0))
    control1 = sum(not fits(t, symmetric) for t in tris)
    control2 = unbalanced(tris[1:])
    print('control, polygon with eta = 0: not fitting', control1)
    print('control, one triangle removed: unbalanced edge vectors', control2)
    assert control1 > 0 and control2 > 0
    print('PASS controls')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    main(sys.argv[1] if len(sys.argv) > 1 else 'triangles.json')
