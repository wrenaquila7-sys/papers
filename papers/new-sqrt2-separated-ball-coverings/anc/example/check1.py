#!/usr/bin/env python3
"""Exact certificate check for a periodic example (Python integers and fractions only).

usage: python3 check1.py NAME      (reads NAME.xyz and NAME.tet)

NAME.xyz : line 1: a positive integer DEN (all coordinates are integers / DEN);
           lines 2-4: the three period vectors (integer rows);
           remaining lines: one site representative per line (three integers).
NAME.tet : one tetrahedron per line, sixteen integers  i s1 s2 s3  (four times):
           the vertex is site i translated by s1*P1+s2*P2+s3*P3.

Checked, all in exact arithmetic, in the units where coordinates are integers/DEN:
 (a) every listed tetrahedron is nondegenerate and its circumradius is < 1;
 (b) strict empty spheres: every centre other than the four vertices is strictly outside
     the circumsphere (all lattice translates that could come within distance 1 of the
     circumcentre are enumerated, with a proved enumeration box);
 (c) the listed tetrahedra are pairwise inequivalent under the period lattice and
     their volumes add up to the volume of a period; every triangle lies in exactly
     two tetrahedra (counted modulo the lattice with multiplicity);
 (d) every two distinct centres are at squared distance > 2 (strictly);
 (e) degrees of all edge classes (number of tetrahedra around the edge); for every
     tetrahedron: f = number of its edges of degree five, and whether it is
     intermediate, i.e. all six T = 3 l^2 / 8 lie in the open interval (.763, 1.2).
By (a)-(c) the list is THE Delaunay triangulation (it is unique, since the empty-sphere
tests are strict), the covering radius is the largest circumradius < 1, so the unit
balls cover; by (d) the separation is > sqrt2.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations, product
from math import isqrt


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def sub(u, v):
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def add(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def det3(a, b, c):
    return dot(a, cross(b, c))


def main(name, quiet=False):
    rows = [tuple(int(x) for x in ln.split()) for ln in open(name + '.xyz') if ln.strip() and not ln.startswith('#')]
    DEN = rows[0][0]
    P = rows[1:4]
    X = rows[4:]
    N = len(X)
    V = det3(*P)
    assert V > 0 and DEN > 0
    # dual vectors n_i (n_i . P_j = V delta_ij)
    nd = [cross(P[1], P[2]), cross(P[2], P[0]), cross(P[0], P[1])]
    for i in range(3):
        for j in range(3):
            assert dot(nd[i], P[j]) == (V if i == j else 0)

    def rad(rho2_num, rho2_den=1):
        """integers r_k with r_k >= rho*|n_k|/V, where rho^2 = rho2_num/rho2_den * DEN^2."""
        out = []
        for k in range(3):
            # need r^2 V^2 rho2_den >= rho2_num DEN^2 |n_k|^2
            rhs = rho2_num * DEN * DEN * dot(nd[k], nd[k])
            r = isqrt(rhs // (V * V * rho2_den)) + 1
            assert r * r * V * V * rho2_den >= rhs
            out.append(r)
        return out

    def lift(v):
        i, s = v
        return (X[i][0] + s[0] * P[0][0] + s[1] * P[1][0] + s[2] * P[2][0],
                X[i][1] + s[0] * P[0][1] + s[1] * P[1][1] + s[2] * P[2][1],
                X[i][2] + s[0] * P[0][2] + s[1] * P[1][2] + s[2] * P[2][2])

    def candidates(cnum, cden, r):
        """all lifted vertices (j, s) with s in the box around (c - x_j) M^-1, c = cnum/cden."""
        for j in range(N):
            # g_k = (c - x_j) . n_k / V
            base = []
            for k in range(3):
                num = dot(sub(cnum, tuple(cden * t for t in X[j])), nd[k])
                g = Fr(num, cden * V)
                lo = g.numerator // g.denominator
                base.append(range(lo - r[k], lo + r[k] + 2))
            for s in product(*base):
                yield (j, s)

    tets = []
    for ln in open(name + '.tet'):
        if not ln.strip() or ln.startswith('#'):
            continue
        a = [int(x) for x in ln.split()]
        assert len(a) == 16
        tets.append(tuple((a[4 * m], (a[4 * m + 1], a[4 * m + 2], a[4 * m + 3])) for m in range(4)))

    def canon(vs):
        vs = sorted(vs)
        s0 = vs[0][1]
        return tuple((i, sub(s, s0)) for i, s in vs)

    # (a), (b)
    r1 = rad(1)
    vol6 = 0
    maxR2 = Fr(0)
    minpow = None
    seen = set()
    for t in tets:
        assert len(set(t)) == 4
        c = canon(t)
        assert c not in seen, 'duplicate tetrahedron'
        seen.add(c)
        p = [lift(v) for v in t]
        b, cc, d = sub(p[1], p[0]), sub(p[2], p[0]), sub(p[3], p[0])
        D0 = det3(b, cc, d)
        assert D0 != 0
        vol6 += abs(D0)
        bb, c2, dd = dot(b, b), dot(cc, cc), dot(d, d)
        cd, db, bc = cross(cc, d), cross(d, b), cross(b, cc)
        n = tuple(bb * cd[k] + c2 * db[k] + dd * bc[k] for k in range(3))
        w = 2 * D0
        if w < 0:
            w = -w; n = tuple(-x for x in n)
        nn = dot(n, n)
        # the four vertices are on the sphere
        for q in p:
            y = sub(q, p[0])
            assert w * w * dot(y, y) - 2 * w * dot(y, n) == 0
        R2 = Fr(nn, w * w * DEN * DEN)
        assert R2 < 1, 'circumradius >= 1'
        maxR2 = max(maxR2, R2)
        cnum = tuple(w * p[0][k] + n[k] for k in range(3))   # centre = cnum / w
        tv = set(t)
        for v in candidates(cnum, w, r1):
            if v in tv:
                continue
            y = sub(lift(v), p[0])
            pw = w * w * dot(y, y) - 2 * w * dot(y, n)       # = w^2 (|q-c|^2 - R^2)
            assert pw > 0, ('point inside or on a circumsphere', t, v)
            pwn = Fr(pw, w * w * DEN * DEN)
            if minpow is None or pwn < minpow:
                minpow = pwn
    # (c)
    assert vol6 == 6 * V, ('volume', vol6, 6 * V)
    faces = {}
    for t in tets:
        for f in combinations(t, 3):
            k = canon(f)
            faces[k] = faces.get(k, 0) + 1
    assert all(m == 2 for m in faces.values()), 'a triangle is not in exactly two tetrahedra'
    # (d)
    r2 = rad(2)
    mind2 = None
    for i in range(N):
        ci = X[i]
        for v in candidates(ci, 1, r2):
            if v == (i, (0, 0, 0)):
                continue
            y = sub(lift(v), ci)
            d2 = dot(y, y)
            if mind2 is None or d2 < mind2:
                mind2 = d2
    assert mind2 > 2 * DEN * DEN, 'separation <= sqrt2'
    # (e)
    def ekey(a, b):
        return canon((a, b))
    deg = {}
    for t in tets:
        for a, b in combinations(t, 2):
            k = ekey(a, b)
            deg[k] = deg.get(k, 0) + 1
    hist = {}
    for m in deg.values():
        hist[m] = hist.get(m, 0) + 1
    bad = []
    fh = {}
    for ti, t in enumerate(tets):
        f = 0; inter = True; Ts = []; dg = []
        for a, b in combinations(t, 2):
            y = sub(lift(b), lift(a))
            l2 = dot(y, y)
            # T = 3 l2 / (8 DEN^2) in (763/1000, 6/5) ?
            if not (763 * 8 * DEN * DEN < 3000 * l2 and 5 * 3 * l2 < 6 * 8 * DEN * DEN):
                inter = False
            Ts.append(Fr(3 * l2, 8 * DEN * DEN)); dg.append(deg[ekey(a, b)])
            f += deg[ekey(a, b)] == 5
        fh[(f, inter)] = fh.get((f, inter), 0) + 1
        if inter and f >= 5:
            bad.append((ti, f, dg, Ts))
    res = dict(N=N, ntet=len(tets), maxR2=maxR2, mind2=Fr(mind2, DEN * DEN), minpow=minpow, deghist=hist, fh=fh, bad=bad,
               density=Fr(N * DEN ** 3, V))
    if not quiet:
        print('%s: %d sites, %d tetrahedra per period, DEN=%d' % (name, N, len(tets), DEN))
        print(' max R^2 = %.12f < 1 ; min squared distance = %.12f > 2 ; ratio = %.9f' % (maxR2, res['mind2'], res['mind2'] / maxR2))
        print(' min power of a non-vertex centre w.r.t. a circumsphere = %.3e > 0 (strict Delaunay, unique)' % minpow)
        print(' sites per unit volume = %.9f  (covering density %.6f; bcc 5 sqrt5/32 = 0.349386, 1.463503)' % (res['density'], float(res['density']) * 4.1887902047863905))
        print(' edge classes by degree:', dict(sorted(hist.items())))
        print(' tetrahedra by (f, intermediate):', dict(sorted(fh.items())))
        for ti, f, dg, Ts in bad:
            print(' VIOLATING tet row %d: f=%d degrees %s T=%s' % (ti, f, dg, ' '.join('%.6f' % float(x) for x in Ts)))
        print('PASS (a)-(e).  Intermediate tetrahedra with f>=5: %d' % len(bad))
    return res


if __name__ == '__main__':
    main(sys.argv[1])
