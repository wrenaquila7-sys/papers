"""Finite checks for "Sharp vertex isoperimetry for permutations under transpositions".

Python 3.10 or later, standard library only. Every check is an assertion. The program
prints one line each for Parts 1 and 2, two for Part 3 and finally PASS. No proof in the paper depends on
it, and it cannot certify any asymptotic statement.

Permutations are tuples p of 0, ..., n-1, where p[i] is the label of row i. An exchange
swaps two entries of p. In the star graph only exchanges with row 0 (the centre, row 1
of the paper) are allowed.
"""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, exp, factorial, lgamma, pi, sqrt


def swap(p, i, k):
    q = list(p)
    q[i], q[k] = q[k], q[i]
    return tuple(q)


def exc(p):
    return sum(1 for i, v in enumerate(p) if v > i)


def sign(p):
    seen = [False] * len(p)
    s = 1
    for i in range(len(p)):
        length = 0
        j = i
        while not seen[j]:
            seen[j] = True
            j = p[j]
            length += 1
        if length and length % 2 == 0:
            s = -s
    return s


# ---------------------------------------------------------------------------
# Part 1 (exact). Proposition on the finite spread, and the function on S_4.
# ---------------------------------------------------------------------------

def part1():
    for n in range(2, 8):
        perms = list(permutations(range(n)))
        value = {}
        signed = [0] * n
        for p in perms:
            x = exc(p)
            g = sign(p) * (-1) ** x
            value[p] = Fraction(x) + Fraction(g, 2)
            signed[x] += sign(p)
        # signed enumeration: sum of sign * t^exc equals (1-t)^(n-1)
        assert signed == [(-1) ** k * comb(n - 1, k) for k in range(n)]
        edges = 0
        for p in perms:
            for i, k in combinations(range(n), 2):
                assert abs(value[p] - value[swap(p, i, k)]) == 1
                edges += 1
        mean = sum(value.values()) / len(perms)
        var = sum((v - mean) ** 2 for v in value.values()) / len(perms)
        formula = Fraction(n + 1, 12) + Fraction(1, 4) * (1 - Fraction(2 ** (n - 1), factorial(n)) ** 2)
        assert var == formula
        assert (var > Fraction(n + 1, 12)) == (n >= 3)
        if n == 4:
            assert var == Fraction(23, 36)
    # a 1-Lipschitz function on the transposition graph of S_4 with variance 95/144
    table = ("0123 0 0132 -1 0213 1 0231 0 0312 0 0321 1 1023 1 1032 0 1203 0 1230 -1 1302 -1 1320 0 "
             "2013 0 2031 -1 2103 -1 2130 -2 2301 0 2310 -1 3012 -1 3021 0 3102 -2 3120 -1 3201 -1 3210 0").split()
    f = {tuple(int(c) for c in table[2 * t]): Fraction(int(table[2 * t + 1])) for t in range(24)}
    assert sorted(f) == sorted(permutations(range(4)))
    for p in f:
        for i, k in combinations(range(4), 2):
            assert abs(f[p] - f[swap(p, i, k)]) <= 1
    mean = sum(f.values()) / 24
    var4 = sum((v - mean) ** 2 for v in f.values()) / 24
    assert var4 == Fraction(95, 144) and var4 > Fraction(23, 36)
    # control: the same check rejects a function that is not 1-Lipschitz
    bad = dict(f)
    bad[(0, 1, 2, 3)] = Fraction(3)
    assert any(abs(bad[p] - bad[swap(p, i, k)]) > 1 for p in bad for i, k in combinations(range(4), 2))
    print("spread: exc + sign*(-1)^exc/2 has increment 1 on every edge and the stated variance for n = 2..7,"
          " n = 4 gives 23/36, a 1-Lipschitz function on S_4 has variance 95/144")


# ---------------------------------------------------------------------------
# Part 2 (exact). The star graph: the cut by one label at the centre, and n = 4.
# ---------------------------------------------------------------------------

def components(vertices, neighbours):
    """Sizes of the connected components of the graph induced on the set vertices."""
    left = set(vertices)
    sizes = []
    while left:
        stack = [left.pop()]
        size = 1
        while stack:
            p = stack.pop()
            for q in neighbours[p]:
                if q in left:
                    left.remove(q)
                    stack.append(q)
                    size += 1
        sizes.append(size)
    return sizes


def splits_evenly(sizes):
    """Can the components be divided into two groups of equal total size?"""
    total = sum(sizes)
    if total % 2:
        return False
    reach = {0}
    for s in sizes:
        reach |= {r + s for r in reach}
    return total // 2 in reach


def part2():
    for n in range(3, 8):
        perms = list(permutations(range(n)))
        nb = {p: [swap(p, 0, i) for i in range(1, n)] for p in perms}
        rest = [p for p in perms if p[0] != 0]
        sizes = components(rest, nb)
        assert sorted(sizes) == [factorial(n - 1)] * (n - 1)
        assert len(perms) - len(rest) == factorial(n - 1)
    n = 4
    perms = list(permutations(range(n)))
    nb = {p: [swap(p, 0, i) for i in range(1, n)] for p in perms}
    # no vertex bisection with six deleted vertices
    count = 0
    for cut in combinations(perms, 6):
        removed = set(cut)
        rest = [p for p in perms if p not in removed]
        assert not splits_evenly(components(rest, nb))
        count += 1
    assert count == comb(24, 6)
    # the construction with eight deleted vertices: label 0 at the centre, and in the
    # copy where label 0 sits in row 3, label 1 at the centre
    removed = {p for p in perms if p[0] == 0 or (p[3] == 0 and p[0] == 1)}
    assert len(removed) == 8
    side_a = {p for p in perms if p not in removed and (p[1] == 0 or (p[3] == 0 and p[1] == 1))}
    side_b = {p for p in perms if p not in removed and p not in side_a}
    assert len(side_a) == len(side_b) == 8
    assert all(q not in side_b for p in side_a for q in nb[p])
    # control: the search does find the balanced separators of size six
    found = 0
    for cut in combinations(perms, 6):
        removed = set(cut)
        if max(components([p for p in perms if p not in removed], nb)) <= 12:
            found += 1
    assert found == 4
    print("star: the cut leaves n-1 components of size (n-1)! for n = 3..7,"
          " n = 4 has no vertex bisection with 6 deleted vertices among", count,
          "sets and one with 8, balanced separators of size 6 found:", found)


# ---------------------------------------------------------------------------
# Part 3 (FLOAT). The bounds for the bandwidth of the two orders.
# ---------------------------------------------------------------------------

def joint_exc_half(n):
    """P[x][y] = Prob(exc = x, Y = y) for a uniform permutation, Y = #{i < h: p[i] < h}, h = n // 2.

    Rows are scanned in increasing order. After t rows let o be the number of rows i < t
    with p[i] >= t. Then o is a Markov chain. With q = o / (n - t), row t receives a label
    below t with probability q, label t is already used with probability q, independently,
    and otherwise row t is a fixed point with probability 1 / (n - t - o). Row t is an
    excedance when its label exceeds t. Finally Y = h - o at time h.
    """
    h = n // 2

    def rates(t, o):
        m = n - t
        q = o / m
        free = m - o
        fix = 1.0 / free if free > 0 else 0.0
        down = q * q
        stay0 = q * (1 - q) + (1 - q) ** 2 * fix
        stay1 = (1 - q) * q
        up = (1 - q) ** 2 * (1 - fix)
        return down, stay0, stay1, up

    # forward: fwd[o][x] after t rows, x = number of excedances among them
    fwd = [[1.0]]
    for t in range(h):
        new = [[0.0] * (t + 2) for _ in range(t + 2)]
        for o, row in enumerate(fwd):
            down, stay0, stay1, up = rates(t, o)
            for x, w in enumerate(row):
                if w == 0.0:
                    continue
                if o > 0:
                    new[o - 1][x] += w * down
                new[o][x] += w * stay0
                new[o][x + 1] += w * stay1
                new[o + 1][x + 1] += w * up
        fwd = new
    # backward: bwd[o][x] = Prob(x excedances among the rows t, ..., n-1 | o at time t)
    bwd = [[1.0]]
    for t in range(n - 1, h - 1, -1):
        top = min(t, n - t)
        new = []
        for o in range(top + 1):
            down, stay0, stay1, up = rates(t, o)
            row = [0.0] * (n - t + 1)
            if o > 0 and down > 0.0:
                for x, w in enumerate(bwd[o - 1]):
                    row[x] += down * w
            if o < len(bwd):
                for x, w in enumerate(bwd[o]):
                    row[x] += stay0 * w
                    row[x + 1] += stay1 * w
            if o + 1 < len(bwd) and up > 0.0:
                for x, w in enumerate(bwd[o + 1]):
                    row[x + 1] += up * w
            new.append(row)
        bwd = new
    law = [[0.0] * (h + 1) for _ in range(n + 1)]
    for o in range(min(len(fwd), len(bwd))):
        y = h - o
        if y < 0:
            continue
        for x1, w1 in enumerate(fwd[o]):
            if w1 == 0.0:
                continue
            for x2, w2 in enumerate(bwd[o]):
                law[x1 + x2][y] += w1 * w2
    return law


def order_bound(law):
    """Largest value of Prob(X = k, Y >= y) + Prob(X = k+1, Y <= y+1) over the occupied cells."""
    best = 0.0
    width = len(law[0])
    for k in range(len(law) - 1):
        if sum(law[k]) + sum(law[k + 1]) <= best:
            continue
        upper = [0.0] * (width + 1)
        for y in range(width - 1, -1, -1):
            upper[y] = upper[y + 1] + law[k][y]
        lower = [0.0] * (width + 2)
        acc = 0.0
        for y in range(width):
            acc += law[k + 1][y]
            lower[y] = acc
        lower[width] = acc
        lower[width + 1] = acc
        for y in range(width):
            if law[k][y] > 0.0:
                best = max(best, upper[y] + lower[y + 1])
    return best


def logcomb(a, b):
    if b < 0 or b > a:
        return None
    return lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)


def joint_star(n):
    """law[x][y] estimates Prob(X* = x, Y* = y), X* = 2R - d0 + J as in Section 9."""
    d0 = n // 2
    h0 = (n - 1) // 2
    h1 = h0 // 2
    law = {}
    for jay in (0, 1):
        pj = d0 / n if jay else 1 - d0 / n
        size = d0 - jay
        for r in range(h0 + 1):
            a = logcomb(h0, r)
            b = logcomb(n - 1 - h0, size - r)
            if a is None or b is None:
                continue
            pr = pj * exp(a + b - logcomb(n - 1, size))
            row = [0.0] * (h1 + 1)
            if pr < 1e-30:
                # negligible level, kept as an empty row
                law[2 * r - d0 + jay] = row
                continue
            for y in range(h1 + 1):
                c = logcomb(h1, y)
                e = logcomb(h0 - h1, r - y)
                if c is None or e is None:
                    continue
                row[y] = pr * exp(c + e - a)
            law[2 * r - d0 + jay] = row
    return law


def star_bound(law):
    best = 0.0
    for x in sorted(law, key=lambda v: -sum(law[v])):
        nxt = law.get(x + 1)
        if nxt is None:
            nxt = [0.0] * len(law[x])
        if sum(law[x]) + sum(nxt) <= best:
            continue
        width = len(law[x])
        upper = [0.0] * (width + 1)
        for y in range(width - 1, -1, -1):
            upper[y] = upper[y + 1] + law[x][y]
        lower = [0.0] * (width + 2)
        acc = 0.0
        for y in range(width):
            acc += nxt[y]
            lower[y] = acc
        lower[width] = acc
        lower[width + 1] = acc
        for y in range(width):
            if law[x][y] > 0.0:
                best = max(best, upper[y] + lower[y + 1])
    return best


def part3():
    # the recursion against enumeration, n = 2..7
    for n in range(2, 8):
        h = n // 2
        count = [[0] * (h + 1) for _ in range(n + 1)]
        for p in permutations(range(n)):
            count[exc(p)][sum(1 for i in range(h) if p[i] < h)] += 1
        law = joint_exc_half(n)
        worst = max(abs(law[x][y] - count[x][y] / factorial(n)) for x in range(n + 1) for y in range(h + 1))
        assert worst < 1e-12
        # control: a shifted table is rejected
        assert max(abs(law[x][y] - count[x - 1][y] / factorial(n)) for x in range(1, n + 1) for y in range(h + 1)) > 1e-3
    # the star statistics against enumeration, n = 3..7
    for n in range(3, 8):
        d0 = n // 2
        h0 = (n - 1) // 2
        h1 = h0 // 2
        count = {}
        for p in permutations(range(n)):
            r = sum(1 for i in range(1, h0 + 1) if p[i] < d0)
            y = sum(1 for i in range(1, h1 + 1) if p[i] < d0)
            key = (2 * r - d0 + (1 if p[0] < d0 else 0), y)
            count[key] = count.get(key, 0) + 1
        law = joint_star(n)
        total = 0.0
        for x, row in law.items():
            for y, w in enumerate(row):
                total += w
                assert abs(w - count.get((x, y), 0) / factorial(n)) < 1e-12
        assert abs(total - 1) < 1e-12
    out = []
    for n in (80, 320):
        law = joint_exc_half(n)
        assert abs(sum(sum(row) for row in law) - 1) < 1e-9
        out.append("n = %d: %.3f" % (n, order_bound(law) * sqrt(n)))
    print("FLOAT bandwidth bound for the order by (exc, Y), in units of V/sqrt(n):", ", ".join(out),
          "(limit sqrt(6/pi) = %.3f)" % sqrt(6 / pi))
    out = []
    for n in (2500, 10000):
        law = joint_star(n)
        assert abs(sum(sum(row) for row in law.values()) - 1) < 1e-9
        out.append("n = %d: %.3f" % (n, star_bound(law) * sqrt(n)))
    print("FLOAT bandwidth bound for the star order, in units of V/sqrt(n):", ", ".join(out),
          "(limit sqrt(2/pi) = %.3f)" % sqrt(2 / pi))


if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("PASS")
