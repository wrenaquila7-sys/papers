"""Exact checks of the algebraic identities used in the paper.

Run:  python3 check.py
All checks use exact rational arithmetic (fractions.Fraction), except the last
block, which locates the threshold a = H(a) of Theorem 1.7 in floating point.
The script prints one line per block and ends with "all checks passed".
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb, factorial, log2, prod


def compose(word, r, t):
    """Return (ratio, translation) of f_{w_1} o ... o f_{w_n}, f_i(x) = r_i x + t_i."""
    ratio, trans = F(1), F(0)
    for i in word:
        trans += ratio * t[i]
        ratio *= r[i]
    return ratio, trans


# 1. Identity (3.4), the differences (3.5) and the map Theta of (3.6).
for k in range(2, 9):
    x = [F(0), F(1)] + [F(5 * i - 17, 7) for i in range(2, k)]      # normalized fixed points
    r = [F(i + 2, i + 5) for i in range(k)]                         # ratios in (0,1)
    t = [(1 - r[i]) * x[i] for i in range(k)]
    cls = Counter([0, 1] + list(range(k)))                          # letters 1,2 twice, others once

    def diff(i, j, prefix=()):
        """Difference of the translations of prefix+ij+s and prefix+ji+s within the class."""
        rest = tuple((cls - Counter(prefix + (i, j))).elements())
        u, v = prefix + (i, j) + rest, prefix + (j, i) + rest
        assert Counter(u) == Counter(v) == cls
        (ru, tu), (rv, tv) = compose(u, r, t), compose(v, r, t)
        assert ru == rv
        return tu - tv

    for i in range(k):
        for j in range(k):
            if i != j and cls[i] + cls[j] >= 2:
                assert diff(i, j) == (1 - r[i]) * (1 - r[j]) * (x[i] - x[j])    # (3.4)
    A0 = diff(1, 0)
    assert A0 == (1 - r[0]) * (1 - r[1])
    theta_r = [diff(1, 0, (i,)) / A0 for i in range(k)]
    theta_x = [diff(i, 0) / A0 for i in range(2, k)]
    assert theta_r == r
    assert theta_x == [(1 - r[i]) * x[i] / (1 - r[1]) for i in range(2, k)]
    assert [th * (1 - r[1]) / (1 - r[i]) for th, i in zip(theta_x, range(2, k))] == x[2:]
print("1. identity (3.4), differences (3.5) and inverse of Theta: ok for k = 2..8")

# 2. Overlap identity in the proof of Theorem 1.3.
for m in range(3, 41):
    b = F(3, 4)
    S = sum(b ** j for j in range(1, m))
    a = 1 / S
    assert 0 < a < 1
    assert a * (1 + S) - 1 - a * a * S == (1 - a) * (a * S - 1) == 0
    w1 = (0,) + (1,) * m + (0,)
    w2 = (1, 0, 0) + (1,) * (m - 1)
    for t in [(F(0), F(1)), (F(-5), F(7)), (F(2, 3), F(2, 3))]:
        assert compose(w1, (a, b), t) == compose(w2, (a, b), t)
    # same fixed point: the two maps commute
    y = F(4, 9)
    t = ((1 - a) * y, (1 - b) * y)
    assert compose(w1, (a, b), t) == compose(w2, (a, b), t)
print("2. the words 1 2^m 1 and 2 1 1 2^(m-1) coincide on a S(b) = 1: ok for m = 3..40")

# 3. Merging the two equal words (proof of Theorem 1.3), k = 2, m = 3, n = 5.
m, n = 3, 5
b = F(3, 4)
a = 1 / sum(b ** j for j in range(1, m))
p = (F(2, 3), F(1, 3))
P = p[0] ** 2 * p[1] ** m
maps = Counter()
for w in product(range(2), repeat=n):
    maps[compose(w, (a, b), (F(0), F(1)))] += prod(p[i] for i in w)
assert sum(maps.values()) == 1 and len(maps) < 2 ** n
for q in (2, 3, 4):
    B = sum(p[i] ** q * (a, b)[i] ** (1 - q) for i in range(2))
    merged_once = B ** n + (2 ** q - 2) * P ** q * (a * a * b ** m) ** (1 - q)
    merged_all = sum(v ** q * rt[0] ** (1 - q) for rt, v in maps.items())
    assert B ** n < merged_once == merged_all
print("3. merging two equal words adds (2^q - 2) P^q (a^2 b^m)^(1-q): ok")

# 4. Bound (4.6): the sum over words of the largest Bernoulli probability.
for size in (2, 3):
    for n in range(1, 13):
        total = F(0)
        for counts in product(range(n + 1), repeat=size):
            if sum(counts) == n:
                number = factorial(n) // prod(factorial(c) for c in counts)
                total += number * prod(F(c, n) ** c for c in counts)
        assert total <= comb(n + size - 1, size - 1) <= (n + 1) ** size
print("4. bound (4.6): ok for alphabets of size 2, 3 and n <= 12")

# 5. Determinant in the proof of Proposition 11.1, with Gaussian rationals.
def cmul(u, v):
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

for c in [(F(1, 3), F(1, 2)), (F(-2, 5), F(3, 7)), (F(0), F(-1, 2))]:
    for z in [(F(5, 3), F(-7, 4)), (F(0), F(9, 2)), (F(-11, 6), F(0))]:
        th, w = [], z
        for _ in range(4):
            th.append(w[0])
            w = cmul(c, w)
        assert th[1] ** 2 - th[0] * th[2] == c[1] ** 2 * (z[0] ** 2 + z[1] ** 2)
        twore, mod2 = 2 * c[0], c[0] ** 2 + c[1] ** 2
        assert th[2] == twore * th[1] - mod2 * th[0] and th[3] == twore * th[2] - mod2 * th[1]
        assert z[1] == (c[0] * th[0] - th[1]) / c[1]
print("5. recurrence, determinant and recovery of Im z: ok")

# 6. Identity (9.5): the stopped prefix through the retained and the sparse sum.
r, t = (F(1, 2), F(1, 3)), (F(-1, 3), F(4, 5))
n0, ell = 2, 2
count = 0
for N in (1, 2):
    for V in product(range(2), repeat=N * ell * n0):
        scale, X, Xs = F(1), F(0), F(0)
        for j in range(N):
            blocks = [V[(j * ell + i) * n0:(j * ell + i + 1) * n0] for i in range(ell)]
            inner = F(1)
            for i, blk in enumerate(blocks):
                rb, tb = compose(blk, r, t)
                if i < ell - 1:
                    X += scale * inner * tb
                else:
                    Xs += scale * inner * tb
                inner *= rb
            scale *= inner
        rV, tV = compose(V, r, t)
        assert rV == scale and tV == X + Xs
        for cut in range(len(V) + 1):
            W, z = V[:cut], V[cut:]
            rz, tz = compose(z, r, t)
            assert compose(W, r, t)[1] == X + Xs - (scale / rz) * tz
            count += 1
print("6. identity (9.5): ok on", count, "pairs of a word and a prefix")

# 7. Remark 9.4: p1 = (1 + sqrt 3)/4, p2 = (3 - sqrt 3)/12, in Q(sqrt 3) as pairs (u, v) = u + v sqrt 3.
def smul(u, v):
    return (u[0] * v[0] + 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

p1, p2 = (F(1, 4), F(1, 4)), (F(1, 4), F(-1, 12))
assert (p1[0] + 3 * p2[0], p1[1] + 3 * p2[1]) == (F(1), F(0))
s1, s2 = smul(p1, p1), smul(p2, p2)
assert (s1[0] + 3 * s2[0], s1[1] + 3 * s2[1]) == (F(1, 2), F(0))
print("7. Remark 9.4: p1 + 3 p2 = 1 and p1^2 + 3 p2^2 = 1/2: ok")

# 8. Theorem 1.7: product structure of the sections, and the threshold a = H(a).
a = F(4, 5)
for d in (2, 3, 4):
    M = d - 1
    for w in product((0, 1), repeat=7):
        R, pieces, points = F(1), [{F(0)} for _ in range(M)], {tuple([F(0)] * M)}
        for j, letter in enumerate(w):
            if letter == 0:
                i = j % M
                pieces[i] |= {x + R for x in pieces[i]}
                points |= {tuple(c + R * (l == i) for l, c in enumerate(pt)) for pt in points}
            R *= a if letter == 0 else 1 - a
        assert points == set(product(*pieces))

def H(u):
    return -u * log2(u) - (1 - u) * log2(1 - u)

lo, hi = 0.5, 0.999
for _ in range(200):
    mid = (lo + hi) / 2
    if mid > H(mid):
        hi = mid
    else:
        lo = mid
assert abs(lo - 0.7729078) < 1e-6
assert all(u < H(u) for u in (0.3, 0.5, 0.7, 0.77)) and all(u > H(u) for u in (0.78, 0.9, 0.99))
print("8. sections contain the product sets, and a = H(a) at a = %.7f" % lo)
print("all checks passed")
