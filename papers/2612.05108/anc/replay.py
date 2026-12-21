"""Run with python3 -I anc/replay.py from the source directory."""
from fractions import Fraction as Q
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervals import H, spectral_interval

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def positive(rows, scale):
    """Lower triangle of an integer matrix divided by scale.

    After each rounding subtract the current dimension in lattice units.
    The resulting matrix is a lower bound in the semidefinite order.
    """
    n = len(rows)
    assert n and scale > 0
    assert all(len(row) == i + 1 for i, row in enumerate(rows))
    M = [[(x << 55) // scale for x in row] for row in rows]
    for i in range(n):
        M[i][i] -= n
    smallest = M[0][0]
    for k in range(n):
        pivot = M[k][k]
        assert pivot > 0, (k, pivot)
        smallest = min(smallest, pivot)
        column = [M[j][k] for j in range(k, n)]
        for i in range(k + 1, n):
            row = M[i]
            a = -row[k]
            for j in range(k + 1, i + 1):
                row[j] += a * column[j-k] // pivot
            row[i] -= n - k - 1
    return smallest


def coef(m):
    if m == 2:
        return Q(0)
    return (m*(H(m-1) - 1)/(m-2) - Q(1, 2))/(m-1)


def diff(A, i, j, r, s):
    """Bilinear entry at the two contrasts i-j and r-s."""
    return A[i][r] - A[j][r] - A[i][s] + A[j][s]


def matrices(data, n, h, low):
    t = n - 1
    sites = range(n)
    edges = list(combinations(sites, 2))
    N = len(edges)
    den = data["den"]
    assert type(den) is int and den > 0

    def decode(row, size):
        assert len(row) == size and all(type(v) is int for v in row)
        return [Q(v, den) for v in row]

    Z = [decode(row, n) for row in data["Z"]]
    assert len(Z) == n and len(data["C"]) == n - 2
    C = {m: decode(data["C"][m-2], n-m+1) for m in range(2, n)}
    xx0, xx1, yy0, yy1, xy0, xy1 = decode(data["endpoint"], 6)
    rho, = decode([data["circuit"]], 1)
    assert rho >= 0
    b = Q(t, n)*(Q(1, 2) - coef(n))
    fac = h + low

    # W plus the symmetric representative J. Array indices start at zero.
    WJ = [[Q(int(i == j), 2*n) for j in sites] for i in sites]
    WJ[0][0] += Q(1, 2)
    for i, j in edges:
        u = Q(1, 2*j*(j+1))
        WJ[i][i] += u
        WJ[j][j] += u
        WJ[i][j] -= u
        WJ[j][i] -= u
    for m in range(2, n):
        for i in range(m):
            v = Q(1, m) - int(i == m-1)
            WJ[i][i] += v*C[m][0]
            for j in range(m, n):
                value = v*C[m][j-m+1]/2
                WJ[i][j] += value
                WJ[j][i] += value

    def zero():
        return [[0]*n for _ in sites]

    def add(A, m, vector):
        # Add (e_{m+1} - e_m) times the projected row.
        mean = sum(vector, Q(0))/m
        for u, x in enumerate(vector):
            A[m][u] += x - mean
            A[m-1][u] -= x - mean

    def operators(i, j):
        # Evaluate K and N on pp^T, p = e_i - e_j.
        K, T = zero(), zero()
        p = [int(x == i) - int(x == j) for x in sites]
        for m in range(max(2, i+1), n):
            a = coef(m)
            d = a + b/(m-1)
            e = 2*a*sum(p[:m])/m
            add(K, m, [x*x*d - x*e for x in p[:m]])
            s = sum(p[v]*C[m][v-m+1] for v in range(m, n))
            add(T, m, [x*x*C[m][0] + s*x for x in p[:m]])
        return K, T

    # Fixed left multipliers in the xx, yy and xy blocks.
    end = [int(i == t) - int(i == 0) for i in sites]

    def multiplier(z, w, const, diag, outer=0):
        return [[z*Z[i][j] + w*WJ[i][j]
                 + int(i == j)*(const + diag*end[i]) + outer*end[i]*end[j]
                 for j in sites] for i in sites]

    xx = multiplier(1, 0, -fac*rho*4*H(t)/n, fac*xx0)
    yy = multiplier(h*low, 0, 0, fac*yy0, fac*rho)
    xy = multiplier(-fac, fac, 0, fac*xy0)
    uu, vv, ww = (fac*x for x in (xx1, yy1, xy1))

    # Clear denominators before the double loop over edges.
    scale = lcm(den, uu.denominator, vv.denominator, ww.denominator,
                *(x.denominator for M in (xx, yy, xy) for row in M for x in row))
    scale *= fac.denominator*den*lcm(*(
        m*m*(m-1)*coef(m).denominator*b.denominator for m in range(2, n)))

    def integer(v):
        assert scale % v.denominator == 0
        return v.numerator*(scale // v.denominator)

    def clear(A):
        return [[integer(x) for x in row] for row in A]

    Z, xx, yy, xy = map(clear, (Z, xx, yy, xy))
    uu, vv, ww = map(integer, (uu, vv, ww))
    zrows = [[diff(Z, i, t, j, t) + diff(Z, j, t, i, t)
              for j in range(i+1)] for i in range(t)]
    small_z = positive(zrows, scale)

    U, V, W = [], [], []
    for i, j in edges:
        K, T = operators(i, j)
        G = clear([[fac*x for x in row] for row in T])
        J = clear([[fac*(K[u][v] + T[u][v]) for v in sites] for u in sites])
        col_x, col_y, mixed = [], [], []
        for a, b1 in edges:
            dot = (i == a) + (j == b1) - (i == b1) - (j == a)
            diag = int(j == b1 == t) - int(i == a == 0)
            col_x.append(diff(xx, a, b1, i, j)*dot + uu*diag)
            col_y.append(diff(yy, a, b1, i, j)*dot + vv*diag
                         + diff(G, a, b1, a, b1))
            mixed.append(diff(xy, a, b1, i, j)*dot + ww*diag
                         - diff(J, a, b1, a, b1))
        U.append(col_x)
        V.append(col_y)
        W.append(mixed)

    # Eliminate the final X coefficient. Assemble twice the quadratic form.
    r = N - 1
    rows = [[diff(U, i, r, j, r) + diff(U, j, r, i, r)
             for j in range(i+1)] for i in range(r)]
    for i in range(N):
        rows.append([W[j][i] - W[r][i] for j in range(r)]
                    + [V[i][j] + V[j][i] for j in range(i+1)])
    return small_z, positive(rows, scale)


def main():
    lines = Path(__file__).with_name("certificates.jsonl").read_text("ascii").splitlines()
    assert len(lines) == 33
    print(" n  boxes  dimension  minimum Z pivot  minimum joint pivot")
    for n, line in enumerate(lines, 4):
        data = json.loads(line)
        assert data["n"] == n
        h, k = Q(data["h"]), Q(data["k"])
        boxes = spectral_interval(n, h, k)
        p, q = matrices(data, n, h, h/k)
        print(f"{n:2} {boxes:6} {n*(n-1)-1:10} {p:17} {q:20}", flush=True)
    print("PASS for all orders from 4 through 36")


if __name__ == "__main__":
    main()
