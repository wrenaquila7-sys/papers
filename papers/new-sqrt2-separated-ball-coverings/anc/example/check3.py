#!/usr/bin/env python3
"""Check one periodic certificate directly from its two integer data files. Standard library only."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so all checks are active.")


def read(name):
    data = (Path(__file__).resolve().parent / name).read_bytes()
    print(name, sha256(data).hexdigest())
    return [tuple(map(int, row.split())) for row in data.splitlines()]


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def mul(k, a):
    return tuple(k*x for x in a)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def sq(a):
    return dot(a, a)


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def det(u, v, w):
    return dot(u, cross(v, w))


def decimal(n, digits):
    """Exact string for an integer scaled by 10**(-digits)."""
    assert n >= 0
    a, b = divmod(n, 10**digits)
    return f"{a}.{b:0{digits}d}"


def exact(x, digits=15):
    scaled = x * 10**digits
    assert scaled.denominator == 1
    return decimal(scaled.numerator, digits)


def enclose(lo, hi=None, digits=15):
    hi = lo if hi is None else hi
    assert 0 <= lo <= hi
    k = 10**digits
    a, b = lo*k // 1, -((-hi*k) // 1)
    return f"[{decimal(a, digits)}, {decimal(b, digits)}]"


def root_bounds(x):
    k = 10**30
    n = isqrt((x*k*k) // 1)
    return Q(n, k), Q(n+1, k)


def atan_bounds(n):
    # Consecutive even- and odd-length partial sums for arctan(1/n).
    low = sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(24))
    return low, low + Q(1, 49*n**49)


# Assertions about the supplied files. The witness row here is zero-based.
# None of these degrees enter the reconstruction or the incidence counts.
F5 = (5, 5, 5, 6, 5, 5)
F6 = (5,) * 6
claims = {
    # name            sites, scale, tetrahedra, row, degrees in file edge order
    "ex0":             (36, 10**6, 216, 22, (6, 5, 5, 5, 5, 5)),
    "ex8_f5_d2":       (8,    100,  48, 20, F5),
    "ex8_f6":          (8,  10000,  48, 21, F6),
    "ex18_f5_wide":    (18, 10000, 108, 20, F5),
    "ex16_f6_wide":    (16, 10000,  96, 21, F6),
}
parser = ArgumentParser(description=__doc__)
parser.add_argument("name", nargs="?", default="ex8_f5_d2", choices=claims)
name = parser.parse_args().name if __name__ == "__main__" else "ex8_f5_d2"
nsites, scale, ntets, witness, expected_degrees = claims[name]
(S,), *rows = read(name + ".xyz")
assert S == scale and len(rows) == nsites + 3 and all(len(r) == 3 for r in rows)
A, B, C, *sites = rows
basis = A, B, C
dual = cross(B, C), cross(C, A), cross(A, B)
D = det(A, B, C)
assert D > 0
assert all(dot(x, y) == D*(i == j)
           for i, x in enumerate(dual) for j, y in enumerate(basis))
V = Q(D, S**3)
raw = read(name + ".tet")
assert 0 <= witness < len(raw) == ntets and all(len(row) == 16 for row in raw)
tets = [tuple(row[i:i+4] for i in range(0, 16, 4)) for row in raw]
ids = set(range(len(sites)))
assert {v[0] for t in tets for v in t} == ids
assert all(len({v[0] for v in t}) == 4 for t in tets)


def point(v):
    i, a, b, c = v
    return add(add(sites[i], mul(a, A)), add(mul(b, B), mul(c, C)))


def canonical(vertices):
    """Sort and give the first site zero shift, retaining relative lifts."""
    first = min(vertices)
    return tuple((v[0], *sub(v[1:], first[1:])) for v in sorted(vertices))


def images(q, d):
    """All lifts within 2*S of q/d, in integer file units. Yield distance^2*d^2."""
    assert d > 0
    limit = (2*S*d)**2
    widths = [isqrt(limit*sq(b)) for b in dual]
    for i, p in enumerate(sites):
        offset = sub(q, mul(d, p))
        spans = []
        for b, w in zip(dual, widths):
            # |d*D*n_j - b_j . offset| <= w by Cauchy-Schwarz.
            t = dot(b, offset)
            spans.append(range(-((w-t)//(d*D)), (t+w)//(d*D)+1))
        for n in product(*spans):
            v = (i, *n)
            dist = sq(sub(mul(d, point(v)), q))
            if dist <= limit:
                yield v, dist


def sphere(t):
    """Return signed six-volume, centre q/d and squared radius r2/d^2, all raw."""
    a, b, c, e = map(point, t)
    u, v, w = sub(b, a), sub(c, a), sub(e, a)
    h = det(u, v, w)
    assert h != 0
    # Twice the dot products with the centre relative to a are the squared lengths.
    z = add(add(mul(sq(u), cross(v, w)), mul(sq(v), cross(w, u))),
            mul(sq(w), cross(u, v)))
    q, d = add(mul(2*h, a), z), 2*h
    if d < 0:
        q, d = mul(-1, q), -d
    rs = sq(z)
    assert all(sq(sub(mul(d, point(x)), q)) == rs for x in t)
    return h, q, d, rs


def separation():
    pairs = Counter()
    higher = defaultdict(list)
    for i, p in enumerate(sites):
        origin = (i, 0, 0, 0)
        for v, dist in images(p, 1):
            if v == origin:
                continue
            assert dist > 2*S*S, (origin, v, dist)
            pairs[dist, canonical((origin, v))] += 1
            assert v[0] != i  # No nontrivial self-image within distance 2.
            if v[0] > i:
                higher[i].append(v)
    # Both endpoints used as origin. Images excluded by the search have d^2 > 4.
    assert set(pairs.values()) == {2}
    dist, pair = min(pairs)
    least = Q(dist, S*S)
    print("pair orbits at distance <= 2", len(pairs))
    print("minimum squared distance", least, exact(least, 12), pair)
    print("separation", enclose(*root_bounds(least)))

    # Reconstruct every four-site set of diameter <= 2 from the points alone.
    # Each has a unique least site index which can be anchored at shift zero.
    cliques = set()
    for i, neighbors in higher.items():
        for triple in combinations(neighbors, 3):
            if all(sq(sub(point(v), point(w))) <= 4*S*S
                   for v, w in combinations(triple, 2)):
                cliques.add(canonical(((i, 0, 0, 0), *triple)))
    assert cliques == {canonical(t) for t in tets}
    print("four-site orbits of diameter <= 2", len(cliques), "match input")
    return least


def geometry():
    assert len({canonical(t) for t in tets}) == len(tets)
    faces = defaultdict(list)
    stars = defaultdict(list)
    volumes, radii, gaps = [], [], []
    tested = 0
    for row, t in enumerate(tets, 1):
        h, q, d, rs = sphere(t)
        volumes.append(abs(h))
        den = (S*d)**2
        assert rs < den, (row, rs, den)
        radii.append((Q(rs, den), row))
        contacts = set()
        for v, dist in images(q, d):
            assert dist >= rs, (row, v, "inside")
            if dist == rs:
                contacts.add(v)
            else:
                tested += 1
                gaps.append((Q(dist-rs, den), row, v))
        assert contacts == set(t), (row, contacts, t)
        for a, b, c in combinations(sorted(t), 3):
            p, r, s = map(point, (a, b, c))
            opp, = set(t) - {a, b, c}
            side = det(sub(r, p), sub(s, p), sub(point(opp), p))
            assert abs(side) == abs(h)
            faces[canonical((a, b, c))].append(side)
        for e in combinations(t, 2):
            stars[canonical(e)].append(row)
    for f, sides in faces.items():
        assert len(sides) == 2 and sides[0]*sides[1] < 0, (f, sides)
    assert sum(volumes) == 6*D
    assert all(len(set(rows)) == len(rows) for rows in stars.values())
    print("V E F H", len(sites), len(stars), len(faces), len(tets))
    print("cell determinant", D, "volume", V, exact(V, 18))
    print("sum abs determinants", sum(volumes), "minimum", min(volumes))
    print("degrees", sorted(Counter(map(len, stars.values())).items()))
    print("nonvertex tests within 2", tested)
    gap, row, v = min(gaps)
    assert 0 < gap < 3  # Omitted images have power > 4 - 1 = 3.
    print("minimum nonvertex power", gap, enclose(gap), "line", row, v)
    top, row = max(radii)
    print("maximum squared radius", top, enclose(top), "line", row, tets[row-1])
    print("covering radius", enclose(*root_bounds(top)))
    return stars


def a5_counts(stars, least):
    values = {e: Q(3*sq(sub(point(e[0]), point(e[1]))), 8*S*S) for e in stars}
    assert min(values.values()) == 3*least/8
    print("T range over edges", exact(min(values.values())), exact(max(values.values())))
    c = j = excess = 0
    by_f, mid_f = Counter(), Counter()
    for row, t in enumerate(tets, 1):
        edges = [canonical(e) for e in combinations(t, 2)]
        ts = sorted(values[e] for e in edges)
        degrees = tuple(len(stars[e]) for e in edges)
        f = degrees.count(5)
        intermediate = Q(763, 1000) < ts[0] and ts[5] < Q(6, 5)
        if row-1 == witness:
            assert intermediate and degrees == expected_degrees, (name, row, ts, degrees)
            print("claimed row (zero-based)", witness, "degrees", degrees)
            print("witness T bounds (outward)", enclose(ts[0], ts[-1], digits=4))
        by_f[f] += 1
        if ts[0] <= Q(3, 4):
            c += 1
            if ts[3] <= Q(925, 1000) and ts[5] <= Q(110, 100):
                j += 1
        if intermediate:
            print("intermediate line", row, "f", f, "T min/max", exact(ts[0]), exact(ts[-1]))
            mid_f[f] += 1
            excess += max(f-4, 0)
            if f > 4:
                print("witness line", row, t)
                for (a, b), e in zip(combinations(t, 2), edges):
                    print(a[0], b[0], "degree", len(stars[e]), "T", exact(values[e]),
                          "incident lines", stars[e])
    print("all by f", sorted(by_f.items()))
    print("intermediate", sum(mid_f.values()), "by f", sorted(mid_f.items()))
    print("C J E", c, j, excess, "deficit", 55*excess-2*(c-j)-220*j)
    assert c == j == 0 and excess > 0


def density():
    # Machin identity with opposite endpoints for the subtracted interval.
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    lo, hi = root_bounds(5)
    k = Q(4*len(sites), 3)/V
    print("site density", len(sites)/V, enclose(len(sites)/V))
    print("ball density", k, "times pi", enclose(k*pi_lo, k*pi_hi))
    print("bcc", enclose(5*lo*pi_lo/24, 5*hi*pi_hi/24))
    print("ratio", enclose(24*k/(5*hi), 24*k/(5*lo)))
    assert (24*k)**2 > 125


if __name__ == "__main__":
    least = separation()
    stars = geometry()
    a5_counts(stars, least)
    density()
    print("All checks passed.")
