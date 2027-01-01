"""Exact finite examples for the adjacent-swap graph. Python 3.10+, no packages."""
from itertools import combinations, permutations
from math import comb, factorial


def require(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def adjacent(x):
    for i in range(len(x)-1):
        yield x[:i] + x[i+1] + x[i] + x[i+2:]


def inv(x):
    return sum(u > v for u, v in combinations(x, 2))


def closed(A):
    return A | {y for x in A for y in adjacent(x)}


def ideal(words):
    """Close under the interchange of any inverted pair of letters."""
    A = set(words)
    todo = list(A)
    while todo:
        x = todo.pop()
        for i, j in combinations(range(len(x)), 2):
            if x[i] > x[j]:
                y = x[:i] + x[j] + x[i+1:j] + x[i] + x[j+1:]
                if y not in A:
                    A.add(y)
                    todo.append(y)
    return A


def group(n):
    return {''.join(x) for x in permutations('1234567'[:n])}


def witness(n, k, generators, target):
    V = group(n)
    A = ideal(generators.split())
    require(A <= V, n, k, 'invalid word')
    P = {x for x in V if inv(x) <= k}
    counts = len(A), len(closed(P)), len(closed(A))
    require(len(P) == len(A) and counts == target and counts[1] > counts[2],
            n, k, counts)
    print(n, k, *counts)
    return A


def five_letters(A):
    P = {x for x in group(5) if inv(x) <= 2}
    require(P - A == set('13425 14235 23145 31245'.split()), 'removals')
    require(A - P == set('12543 21453 21534 21543'.split()), 'insertions')
    require(closed(P) - closed(A) ==
            set('13452 14325 23415 31425 32145 41235'.split()), 'losses')
    require(closed(A) - closed(P) ==
            set('15243 21543 24153 25134 25143'.split()), 'gains')


def dense_example(A):
    V = group(6)
    U = A | {'125364'}
    B = V - closed(U)
    P = {x for x in V if inv(x) <= 10}
    require(len(U) == 50 and len(closed(U)) == 98, 'enlargement')
    require(closed(B).isdisjoint(U), 'dual')
    counts = len(B), len(closed(P)), len(closed(B))
    require(len(P) == len(B) and counts == (622, 671, 670), counts)
    print(6, 10, *counts)


def small_checks():
    for n, words, size in [(5, '21354 13245', 14), (6, '214356 124365', 20)]:
        A = ideal(words.split())
        require(len(A) == n and len(closed(A)) == size, n, 'tie', len(A))
        degree = max(sum(y in A for y in adjacent(x)) for x in A)
        P = closed({'1234567'[:n]})
        require(degree == 3 and len(closed(P)) == size, n, 'degree', degree)
        print('Radius-one tie', n, size, degree)
    for n, expected in [(4, (4, 6)), (5, (8, 570))]:
        # Every four-set, with no reduction by symmetry or by compression.
        X = sorted(group(n))
        code = {x: 1 << i for i, x in enumerate(X)}
        neighborhoods = [sum(code[y] for y in closed({x})) for x in X]
        best, ties, seen = len(X), 0, 0
        for a, b, c, d in combinations(neighborhoods, 4):
            number = (a | b | c | d).bit_count() - 4
            seen += 1
            if number < best:
                best, ties = number, 0
            ties += number == best
        require((best, ties) == expected and seen == comb(factorial(n), 4),
                n, seen, best, ties)
        print('All four-sets', n, seen, best, ties)


if __name__ == '__main__':
    print('n k size closed_ball closed_example')
    witness(4, 1, '2143', (4, 9, 8))
    five_letters(witness(5, 2, '13254 21543', (14, 29, 28)))
    A6 = witness(6, 3, '124635 126345 134265 142365 143256 214365 321654',
                 (49, 98, 96))
    witness(6, 4, '126354 134625 136245 162345 216435 243165 314265 421653',
            (98, 169, 168))
    dense_example(A6)
    witness(7, 4, '''1235674 1235746 1236475 1236547 1245376
                     1246357 1253476 1263457 1325647 1327456
                     1345267 1352467 2135476 2135647 2136457
                     2145367 2153467 2315467 3125467 4321765''', (174, 343, 342))
    small_checks()
    print('PASS')
