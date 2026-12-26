#!/usr/bin/env python3
"""verify.py: exact checks of the statements of the paper on small sets. Python 3.5 or later, standard library only,
integers only.

Part 1  All 33366 and 349894 nonempty lattice-convex subsets of {0..4}^2 and {0..5}^2, found by deleting vertices
        of the convex hull and compared with the lattice points of the convex hull. For q = 2..6 and q = 2..7
        respectively: Theorem 1.1 with the case of equality, the comparisons of Corollary 1.2,
        and Corollary 1.3.
Part 2  Proposition 1.4 for q = 2..40, Example 7.2 for q = 3..40 and the map of
        Remark 7.1. The squares are constructed directly.
Part 3  Separate tests find counterexamples to five false variants of the statements. The planar tests find a
        failure on a set that is not lattice-convex. An altered triangle must have counts different from those
        of T_5.

Every check is counted. A failed check stops the script with an error. The last line of the output is
"ALL CHECKS PASSED (n checks)".
"""
import sys
from math import gcd

NCHECK = 0


def check(cond, what):
    global NCHECK
    NCHECK += 1
    if not cond:
        print("FAILED: " + what)
        sys.exit(1)


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def hull(points):
    """the vertices of the convex hull in counterclockwise order (two points for a segment, one for a point)"""
    pts = sorted(set(points))
    if len(pts) <= 2:
        return pts
    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def hull_points(points):
    """all lattice points of the convex hull of the given points"""
    h = hull(points)
    if len(h) == 1:
        return set(h)
    if len(h) == 2:
        (x0, y0), (x1, y1) = h
        g = gcd(abs(x1 - x0), abs(y1 - y0))
        return {(x0 + j * (x1 - x0) // g, y0 + j * (y1 - y0) // g) for j in range(g + 1)}
    xs = [p[0] for p in h]
    ys = [p[1] for p in h]
    n = len(h)
    out = set()
    for x in range(min(xs), max(xs) + 1):
        for y in range(min(ys), max(ys) + 1):
            if all(cross(h[i], h[(i + 1) % n], (x, y)) >= 0 for i in range(n)):
                out.add((x, y))
    return out


def classes(points, k):
    return len({tuple(c % k for c in p) for p in points})


def lattice_convex_subsets(side):
    """all nonempty lattice-convex subsets of {0..side-1}^2. Every such set arises from the full grid by deleting
    vertices of the convex hull one at a time: if a lattice-convex set T is properly contained in a lattice-convex set
    S, some vertex of conv(S) is not in T, and S without this vertex is lattice-convex and contains T."""
    full = frozenset((x, y) for x in range(side) for y in range(side))
    seen = {full}
    layer = [full]
    while layer:
        nxt = []
        for s in layer:
            if len(s) == 1:
                continue
            for z in hull(s):
                t = s - {z}
                if t not in seen:
                    seen.add(t)
                    nxt.append(t)
        layer = nxt
    return seen


def planar_statements(n, q):
    """the statements of the paper for one set and one modulus q. n[k] is N_k for k = 1..q+1. Returns a list of
    (name, truth value)."""
    d = n[q + 1] + n[q - 1] - 2 * n[q]
    full = n[q] == q * q
    out = []
    out.append(("(a) bound", full or d <= 1))
    out.append(("(a) threshold", full or d != 1 or 2 * n[q] >= q * (q + 1)))
    out.append(("(b)", (not full) or d <= 2))
    out.append(("(c) inequality", q * q * (n[q + 1] + n[q - 1]) <= (2 * q * q + 2) * n[q]))
    eq = q * q * (n[q + 1] + n[q - 1]) == (2 * q * q + 2) * n[q]
    out.append(("(c) equality", eq == (full and n[q + 1] == (q + 1) ** 2)))
    out.append(("(c) equality, second form", eq == (n[q + 1] == (q + 1) ** 2)))
    delta = lambda k: (k + 1) ** 2 * n[k] - k * k * n[k + 1]
    out.append(("slack", delta(q) >= delta(q - 1) and delta(1) >= 0))
    m = lambda k: k * k - n[k]
    md = m(q + 1) + m(q - 1) - 2 * m(q)
    out.append(("missed classes", md >= 0 and (md >= 1 or m(q) == 0)))
    return out


def part1(side, expected):
    sets = lattice_convex_subsets(side)
    print("Part 1, grid {0..%d}^2: %d nonempty lattice-convex subsets" % (side - 1, len(sets)))
    check(len(sets) == expected, "the number of lattice-convex subsets of the grid of side %d" % side)
    stats = {"tests": 0, "second difference 1 below q^2": 0, "of these with N_q = q(q+1)/2": 0, "equality in (c)": 0,
             "second difference 2": 0}
    for s in sets:
        check(hull_points(s) == set(s), "a generated set is not lattice-convex")
        n = {k: classes(s, k) for k in range(1, side + 3)}
        check(n[1] == 1 and n[side] == len(s) and n[side + 1] == len(s), "N_1 and N_k for k at least the side")
        for q in range(2, side + 2):
            for name, ok in planar_statements(n, q):
                check(ok, "%s for the set %s and q = %d" % (name, sorted(s), q))
            d = n[q + 1] + n[q - 1] - 2 * n[q]
            stats["tests"] += 1
            if d == 1 and n[q] < q * q:
                stats["second difference 1 below q^2"] += 1
                if 2 * n[q] == q * (q + 1):
                    stats["of these with N_q = q(q+1)/2"] += 1
            if d == 2:
                stats["second difference 2"] += 1
            if q * q * (n[q + 1] + n[q - 1]) == (2 * q * q + 2) * n[q]:
                stats["equality in (c)"] += 1
    for key in ("tests", "second difference 1 below q^2", "of these with N_q = q(q+1)/2", "second difference 2",
                "equality in (c)"):
        print("   %s: %d" % (key, stats[key]))
    return sets


def part2():
    for q in range(2, 41):
        b = q * (q + 1) // 2
        a = hull_points([(q, 0), (-1, q), (0, -1)])
        base = {(i, j) for i in range(q) for j in range(q - i)}
        check(a == base | {(q, 0), (-1, q), (0, -1)}, "the lattice points of T_q, q = %d" % q)
        check((classes(a, q - 1), classes(a, q), classes(a, q + 1)) == (b - 2, b, b + 3), "the counts of T_q, q = %d" % q)
        sq = {(x, y) for x in range(q + 1) for y in range(q + 1)}
        check(all(classes(sq, k) == k * k for k in range(1, q + 2)), "the square, q = %d" % q)
    for q in range(3, 41):
        beta = (q + 1) * (q + 2) // 2
        u = {(x, y) for x in range(q + 1) for y in range(q + 1 - x)}
        a = u | {(q, -1), (1, q), (-1, 1)}
        check(len(u) == beta and hull_points(a) == a, "the second family is lattice-convex, q = %d" % q)
        check((classes(a, q - 1), classes(a, q), classes(a, q + 1)) == (beta - 6, beta - 2, beta + 3),
              "the counts of the second family, q = %d" % q)
        check(q * q - (beta - 2) == (q - 1) * (q - 2) // 2 and beta - 2 == q * (q + 1) // 2 + q - 1,
              "the arithmetic of the second family, q = %d" % q)
    t2 = hull_points([(2, 0), (-1, 2), (0, -1)])
    image = {(x - y - 1, -y) for (x, y) in t2}
    check(image == {(-4, -2), (-2, -1), (-1, 0), (0, 0), (0, 1), (1, 0)}, "the image of T_2 under (x,y) -> (x-y-1,-y)")
    check([classes(t2, k) for k in (1, 2, 3)] == [1, 3, 6], "the counts of T_2")
    print("Part 2: T_q and the square for q = 2..40, the second family for q = 3..40, the image of T_2")


def part3(sets5):
    """controls: for each of five false variants a separate test must find a counterexample among the tested sets.
    Then the planar tests must find a failure on a set that is not lattice-convex, and an altered triangle must have
    counts different from those of T_5"""
    fails = {"(a) with the bound 0": 0, "(a) with the threshold q(q+1)/2 + 1": 0, "(c) with the constant 2 + 1/q^2": 0,
             "(b) with the bound 1": 0, "equality in (c) if N_q = q^2": 0}
    for s in sets5:
        n = {k: classes(s, k) for k in range(1, 8)}
        for q in range(2, 7):
            d = n[q + 1] + n[q - 1] - 2 * n[q]
            full = n[q] == q * q
            if not full and d > 0:
                fails["(a) with the bound 0"] += 1
            if not full and d == 1 and 2 * n[q] < q * (q + 1) + 2:
                fails["(a) with the threshold q(q+1)/2 + 1"] += 1
            if q * q * (n[q + 1] + n[q - 1]) > (2 * q * q + 1) * n[q]:
                fails["(c) with the constant 2 + 1/q^2"] += 1
            if full and d > 1:
                fails["(b) with the bound 1"] += 1
            if full and q * q * (n[q + 1] + n[q - 1]) != (2 * q * q + 2) * n[q]:
                fails["equality in (c) if N_q = q^2"] += 1
    print("Part 3, controls:")
    for key in sorted(fails):
        print("   control, %s: rejected on %d tests" % (key, fails[key]))
        check(fails[key] > 0, "the control '%s' was not rejected" % key)
    bad = {(0, 0), (2, 0), (0, 2), (2, 2)}
    check(hull_points(bad) != bad, "the control set that is not lattice-convex was accepted as lattice-convex")
    n = {k: classes(bad, k) for k in range(1, 4)}
    names = [name for name, ok in planar_statements(n, 2) if not ok]
    check("(a) bound" in names, "the control set that is not lattice-convex satisfies (a)")
    print("   control, the set {(0,0),(2,0),(0,2),(2,2)}: not lattice-convex, and it violates: %s" % ", ".join(names))
    wrong = hull_points([(5, 0), (-1, 5), (0, 0)])
    check((classes(wrong, 4), classes(wrong, 5), classes(wrong, 6)) != (13, 15, 18),
          "the control triangle has the counts of T_5")
    print("Part 3: all controls were rejected")


def main():
    sets5 = part1(5, 33366)
    part1(6, EXPECT6)
    part2()
    part3(sets5)
    print("ALL CHECKS PASSED (%d checks)" % NCHECK)


EXPECT6 = 349894

if __name__ == "__main__":
    main()
