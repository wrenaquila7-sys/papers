"""setcheck.py: checks that every set of sets.tsv is lattice-convex, and counts its classes modulo 3 and modulo 4.

A finite set A of lattice points of full dimension is lattice-convex if it contains every lattice point of its convex
hull. The program finds the facet planes of the hull exactly: a plane through three points of A that are not collinear
is a facet plane if all points of A lie on one side of it. Each plane is stored once, with a primitive outer normal. The
program then tests every lattice point of the bounding box against all facet inequalities and compares the points that
pass with A. A point of A is a vertex of the hull if and only if it lies on at least three facet planes. All arithmetic
is in integers.

Usage:  python3 setcheck.py sets.tsv       prints one line per set: name, points, N3, N4, verdict
With the option --selftest the program first removes one point that is not a vertex from the first set of the list and
checks that the test then fails.
"""
import sys
from itertools import combinations, product
from math import gcd

def facets(points):
    found = set()
    for a, b, c in combinations(points, 3):
        u = tuple(b[i] - a[i] for i in range(3)); v = tuple(c[i] - a[i] for i in range(3))
        n = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
        if n == (0, 0, 0): continue
        g = gcd(gcd(n[0], n[1]), n[2])
        n = tuple(x // g for x in n)
        d = sum(n[i] * a[i] for i in range(3))
        s = [sum(n[i] * p[i] for i in range(3)) - d for p in points]
        if all(t <= 0 for t in s): found.add((n, d))
        elif all(t >= 0 for t in s): found.add((tuple(-x for x in n), -d))
    return found

def lattice_convex(points):
    pts = set(points)
    F = facets(sorted(pts))
    # full dimension: some facet plane does not contain all points
    assert any(any(sum(n[i] * p[i] for i in range(3)) != d for p in pts) for n, d in F), "the set lies in a plane"
    box = [range(min(p[i] for p in pts), max(p[i] for p in pts) + 1) for i in range(3)]
    hull = {p for p in product(*box) if all(sum(n[i] * p[i] for i in range(3)) <= d for n, d in F)}
    return hull == pts, len(hull)

def classes(points, q):
    return len({tuple(x % q for x in p) for p in points})

def vertices(points):
    F = facets(sorted(points))
    return {p for p in points if sum(sum(n[i] * p[i] for i in range(3)) == d for n, d in F) >= 3}

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--selftest"]
    sets = []
    for line in open(args[0]):
        w = line.split()
        if not w: continue
        n = int(w[1]); c = list(map(int, w[2:]))
        assert len(c) == 3 * n
        sets.append((w[0], [tuple(c[3 * i:3 * i + 3]) for i in range(n)]))
    if "--selftest" in sys.argv[1:]:
        name, pts = sets[0]
        inner = sorted(set(pts) - vertices(pts))
        ok, m = lattice_convex([p for p in pts if p != inner[0]])
        print("selftest: %s without the point %s, which is not a vertex: lattice-convex %s" % (name, inner[0], ok))
        assert not ok
    bad = 0
    for name, pts in sets:
        assert len(set(pts)) == len(pts)
        ok, m = lattice_convex(pts)
        bad += not ok
        print(name, "points", len(pts), "N3", classes(pts, 3), "N4", classes(pts, 4), "lattice-convex" if ok else "NOT LATTICE-CONVEX (hull has %d lattice points)" % m)
    sys.exit(1 if bad else 0)
