"""Exact combinatorics of E[W^3 w] = 2^-3 sum_tau N_tau kappa_tau hom_tau(Y) (five types), as graph4.py for the fourth power."""
from fractions import Fraction as F
from graph4 import types, kappa_form, hom_sum, random_Y, set_partitions
ALL3 = ['K2^3', 'P3(2,1)', 'K13', 'K3', 'P4']
DEG3 = {'K2^3': (3, 3), 'P3(2,1)': (3, 2, 1), 'K13': (3, 1, 1, 1), 'K3': (2, 2, 2), 'P4': (2, 2, 1, 1)}
COUNT3 = {'K2^3': 4, 'P3(2,1)': 24, 'K13': 8, 'K3': 8, 'P4': 24}
KAPPA3 = {nm: kappa_form(DEG3[nm]) for nm in ALL3}


def closed3(nm, Y):
    n = len(Y)
    R = range(n)
    r = [sum(Y[i]) for i in R]
    if nm == 'K2^3':
        return sum(Y[i][j] ** 3 for i in R for j in R)
    if nm == 'P3(2,1)':
        return sum(sum(x * x for x in Y[j]) * r[j] for j in R)
    if nm == 'K13':
        return sum(x ** 3 for x in r)
    if nm == 'K3':
        return sum(Y[i][j] * Y[j][k] * Y[k][i] for i in R for j in R for k in R)
    if nm == 'P4':
        return sum(r[i] * Y[i][j] * r[j] for i in R for j in R)


def self_test(log=print):
    import random
    from itertools import product
    rnd = random.Random(8)
    T = types(3)
    assert len(T) == 5
    Ys = [random_Y(5, rnd) for _ in range(4)]
    seen = set()
    for key, (cnt, deg) in T.items():
        nv = max(max(e) for e in key) + 1
        vals = [hom_sum(key, nv, Y) for Y in Ys]
        hit = [nm for nm in ALL3 if DEG3[nm] == deg and [closed3(nm, Y) for Y in Ys] == vals]
        assert len(hit) == 1 and COUNT3[hit[0]] == cnt
        seen.add(hit[0])
    assert len(seen) == 5
    pats = sorted({tuple(sorted((rg.count(c) for c in range(max(rg) + 1)), reverse=True)) for rg in set_partitions(6)}, reverse=True)
    for n in (4, 5, 6):
        Y = random_Y(n, rnd, 3)
        m = {p: rnd.randint(-50, 50) for p in pats}

        def lhs(Y):
            s = 0
            for I in product(range(n), repeat=6):
                w = Y[I[0]][I[1]] * Y[I[2]][I[3]] * Y[I[4]][I[5]]
                if w:
                    c = {}
                    for x in I:
                        c[x] = c.get(x, 0) + 1
                    s += w * m[tuple(sorted(c.values(), reverse=True))]
            return s
        rhs = lambda Y: sum(COUNT3[nm] * sum(c * m[p] for p, c in KAPPA3[nm].items()) * closed3(nm, Y) for nm in ALL3)
        assert lhs(Y) == rhs(Y)
        Y[0][1] += 1
        Y[1][0] += 1
        assert lhs(Y) != rhs(Y)
    log('   cubic graph sums: 5 types identified; expansion exact in integers for n = 4, 5, 6; control with entry sum != 0 differs')


if __name__ == '__main__':
    self_test()
    print(KAPPA3)
