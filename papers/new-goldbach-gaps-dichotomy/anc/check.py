"""Companion calculations for the paper

    Bounded gaps between Goldbach numbers, or two primes in every
    admissible 25-tuple.

Run python3 anc/check.py with Python 3.9 or later. Only the standard
library is used and there is no input other than main.tex. The digest
binds the exact bytes of main.tex, and the constants checked below must
occur in it, so an edit of the source or of a constant makes the run
fail. All arithmetic is exact, in integers or rationals, except the
sampling of the local inequalities of Lemma 6, which uses complex
floating-point numbers. The analytic arguments are in the paper and
are not checked here.
"""

from fractions import Fraction as Fr
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import gcd, log
from pathlib import Path
import random


SOURCE = "f340c0bb9974997042361995927668241a3c8749a7a5dd7f739f119e95656b84"

K = 50
M_BOUND = "4.0043"
RANDOM_PAIRS = 240
MODEL_CHOICES = 4096
PRIMORIAL_47 = 614889782588491410
PRIMORIAL_31 = 200560490130
DIAMETER = 110
TUPLES = 18
PAIRS_ALL = 171
PAIRS_USED = 165
RESIDUES = 2842025
SPACING = 900708
WINDOW = 900928


def read_source():
    raw = (Path(__file__).resolve().parent.parent / "main.tex").read_bytes()
    if sha256(raw).hexdigest() != SOURCE:
        raise SystemExit("FAIL: main.tex differs from the text bound to this program")
    assert raw.endswith(b"\n") and b"\r" not in raw and bytes([59]) not in raw
    text = raw.decode("ascii")
    for part in (
        r"P=\prod_{p\le47}p=%d" % PRIMORIAL_47,
        r"R=P+\diam H+\diam H'",
        r"$H_1\le%d$" % DIAMETER,
        r"differ by at most $%d$" % DIAMETER,
        r"interval of length $%d$" % WINDOW,
        r"$[y,y+%d]$" % WINDOW,
        r"M_{%d,1/25}>%s" % (K, M_BOUND),
        r"M_{k,\epsilon}>4m",
        r"$a+b=%d$" % K,
        r"g_j=h'_b-h'_{b+1-j}",
        r"c_0\equiv h'_b-r_p-r'_p\pmod p",
        r"(n+h_i)+(n'+h'_l)=N-h'_b+h_i+h'_l",
        r"There are $%d$ of them" % TUPLES,
        r"Of the $%d$ unordered pairs $\{A,B\}$, exactly $%d$" % (PAIRS_ALL, PAIRS_USED),
        r"Q=\prod_{p\le31}p=%d" % PRIMORIAL_31,
        r"a set of $%d$" % RESIDUES,
        r"this set is $%d$" % SPACING,
        r"from $Y$ to $Y+%d$" % (SPACING - 1),
        r"lies in $[z,z+%d]$" % (2 * DIAMETER),
        r"\frac{p-k+m_p}{p-k}",
        r"\frac{\gamma(p)-|T_p|+|M_p|}{\gamma(p)-r}",
        r"E_u(p)=-p^{-s_u}-p^{-s'_u}+p^{-s_u-s'_u}",
        r"|K_p-K^0_p|\le(3r+9r/2)/\gamma(p)\le8r/(p-1)",
        r"|\rho_p-1|\le32r/p",
        r"(15k/2)^{\omega(\ell)}",
        r"\frac{(p-1)-(k-1-\mu_p)+(m_p-\mu_p)}{(p-1)-(k-1)}",
        r"\nu=(A_1+A_2)^2\ge(A_1+2A_2)A_1",
        r"for $%d$ random pairs" % RANDOM_PAIRS,
        r"all $%d$ choices" % MODEL_CHOICES,
        r"$%d$ tuples and $%d$" % (TUPLES, PAIRS_USED),
        r"number $%d$" % RESIDUES,
        r"distance is $%d$" % SPACING,
    ):
        assert part in text, part
    return text


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(n + 1) if sieve[i]]


def admissible(tup):
    return all(len({h % p for h in tup}) < p for p in primes_upto(len(tup)))


def crt(classes):
    x = 0
    mod = 1
    for p, r in classes.items():
        t = ((r - x) * pow(mod, -1, p)) % p
        x += mod * t
        mod *= p
    return x % mod, mod


PS = primes_upto(K)


def check_constants():
    prod47 = 1
    for p in PS:
        prod47 *= p
    assert PS[-1] == 47 and prod47 == PRIMORIAL_47
    prod31 = 1
    for p in PS:
        if p <= 31:
            prod31 *= p
    assert prod31 == PRIMORIAL_31
    # room for a level below 1/2 with M_{50,1/25} > 4.0043
    theta = Fr(49975, 100000)
    eps = Fr(1, 25)
    assert Fr(2) / theta < Fr(M_BOUND) == Fr(40043, 10000) and theta < Fr(1, 2)
    assert (1 + eps) * theta < 1
    assert (1 + eps) * theta / 2 + (1 - eps) * theta / 2 == theta
    assert WINDOW == SPACING + 2 * DIAMETER
    assert PAIRS_ALL == TUPLES * (TUPLES + 1) // 2
    print("constants: ok")


def prime_tuple():
    tup = [p for p in primes_upto(139) if p >= 29]
    assert len(tup) == 25 and tup[-1] - tup[0] == DIAMETER and admissible(tup)
    assert not admissible([0, 2, 4]) and admissible([0, 2, 6])
    return tup


def largest_admissible(length, size):
    """Largest size of a subset of [0, length] omitting a class modulo each
    prime up to size. Removing a class only shrinks the set, so the search
    stops when the current set cannot beat the best one found."""
    ps = primes_upto(size)
    best = [0]

    def rec(cur, idx):
        if len(cur) <= best[0]:
            return
        if idx == len(ps):
            best[0] = len(cur)
            return
        p = ps[idx]
        count = [0] * p
        for n in cur:
            count[n % p] += 1
        for r in sorted(range(p), key=lambda t: count[t]):
            rec([n for n in cur if n % p != r], idx + 1)

    rec(list(range(length + 1)), 0)
    return best[0]


def check_h25():
    assert largest_admissible(32, 10) >= 10 and largest_admissible(30, 10) < 10
    assert largest_admissible(DIAMETER - 2, 25) == 24
    assert largest_admissible(DIAMETER, 25) >= 25
    print("H(25) = 110, with the control H(10) = 32: ok")


def mixed_system(h, hp):
    """Class c_0 modulo 47#, the shifts g_j and the free class of n at each
    prime, for admissible tuples h and hp with 50 entries in all."""
    a = len(h)
    b = len(hp)
    assert a + b == K and a >= 1 and b >= 1
    assert h == sorted(h) and hp == sorted(hp) and admissible(h) and admissible(hp)
    classes = {}
    free = {}
    for p in PS:
        r = [c for c in range(p) if c not in {x % p for x in h}][0]
        rp = [c for c in range(p) if c not in {x % p for x in hp}][0]
        classes[p] = (hp[-1] - r - rp) % p
        free[p] = (-r) % p
    c0, mod = crt(classes)
    assert mod == PRIMORIAL_47
    g = [hp[-1] - hp[b - 1 - j] for j in range(b)]
    assert g == sorted(g) and g[0] == 0 and g[-1] == hp[-1] - hp[0]
    return c0, g, free


def check_pair(h, hp, rng):
    c0, g, free = mixed_system(h, hp)
    big_r = PRIMORIAL_47 + (h[-1] - h[0]) + (hp[-1] - hp[0])
    for _ in range(3):
        y = Fr(rng.randrange(10 ** 30, 10 ** 31)) + Fr(rng.randrange(0, 97), 97)
        y_up = -((-y.numerator) // y.denominator)
        low = y_up + hp[-1] - h[0] - hp[0]
        n_big = low + ((c0 - low) % PRIMORIAL_47)
        assert n_big % PRIMORIAL_47 == c0 and low <= n_big <= low + PRIMORIAL_47 - 1
        for p in PS + [53]:
            roots = {(-x) % p for x in h} | {(n_big - x) % p for x in g}
            assert len(roots) < p
            if p in free:
                assert free[p] not in roots
        n = rng.randrange(n_big // 4, n_big // 2)
        assert sorted(n_big - n - x for x in g) == [(n_big - hp[-1] - n) + x for x in hp]
        w_low = n_big - hp[-1] + h[0] + hp[0]
        w_high = n_big + h[-1]
        assert y <= y_up <= w_low and w_high <= y_up + big_r - 1 <= y + big_r
        assert w_high - w_low == (h[-1] - h[0]) + (hp[-1] - hp[0])
        for x in h:
            for t in g:
                c = (n + x) + (n_big - n - t)
                assert c == n_big - t + x and c % 2 == 0 and w_low <= c <= w_high
    return c0, g


def random_admissible(size, rng):
    while True:
        omit = {p: rng.randrange(p) for p in primes_upto(max(size, 2))}
        rest = [n for n in range(0, 6000) if all(n % p != omit[p] for p in omit)]
        if len(rest) >= size:
            tup = sorted(rng.sample(rest, size))
            if admissible(tup):
                return tup


def check_mixed_systems(tup):
    rng = random.Random(20261222)
    c0, g = check_pair(tup, tup, rng)
    count = 0
    for a, b in [(25, 25), (24, 26), (2, 48), (1, 49), (10, 40), (49, 1)]:
        for _ in range(40):
            check_pair(random_admissible(a, rng), random_admissible(b, rng), rng)
            count += 1
    assert count == RANDOM_PAIRS
    rejected = 0
    for d in (1, 2):
        n_big = c0 + 10 * PRIMORIAL_47 + d * (PRIMORIAL_47 // 3)
        assert n_big % 3 != c0 % 3
        assert all(n_big % p == c0 % p for p in PS if p != 3)
        if len({(-x) % 3 for x in tup} | {(n_big - x) % 3 for x in g}) == 3:
            rejected += 1
    assert rejected == 2
    print("mixed systems: class modulo 47#, parity, window, 240 random pairs, control: ok")
    return c0, g


def check_matching(tup, g, c0):
    """(F1): for p above the diameters the pairs with p | c_ij form a matching."""
    seen = 0
    diam = max(tup[-1] - tup[0], g[-1] - g[0], 1)
    for t in range(1, 4):
        n_big = c0 + (10 ** 6 + t) * PRIMORIAL_47
        for p in primes_upto(3000):
            if p <= diam:
                continue
            pairs = [(i, j) for i, x in enumerate(tup) for j, s in enumerate(g)
                     if (n_big - s + x) % p == 0]
            assert len({i for i, j in pairs}) == len(pairs) == len({j for i, j in pairs})
            if pairs:
                seen += 1
    assert seen > 0
    print("matching property (F1) at", seen, "primes: ok")


def random_matching(r, rng, keep):
    allowed = [u for u in range(r) if rng.random() < keep]
    pool = allowed[:]
    rng.shuffle(pool)
    pairs = set()
    while len(pool) >= 2 and rng.random() < 0.6:
        pairs.add(frozenset((pool.pop(), pool.pop())))
    return frozenset(allowed), pairs


def local_factor(r, allowed, pairs, weight, x, xp):
    """K_p by enumeration of the p-parts of (d_1..d_r, d'_1..d'_r), where x[u]
    and xp[u] stand for p^(-s_u) and p^(-s'_u) and weight for gamma(p)."""
    total = Fr(0)
    number = 0
    for bits in product((0, 1), repeat=2 * r):
        active = frozenset(u for u in range(r) if bits[u] or bits[r + u])
        ok = (not active) or (len(active) == 1 and next(iter(active)) in allowed) or active in pairs
        if not ok:
            continue
        term = Fr(1)
        for u in range(r):
            if bits[u]:
                term *= -x[u]
            if bits[r + u]:
                term *= -xp[u]
        if active:
            total += term / weight
            number += 1
        else:
            total += term
    return total, number


def check_local_factor():
    rng = random.Random(7)
    cases = 0
    for r in (1, 2, 3, 4, 5):
        for _ in range(60):
            allowed, pairs = random_matching(r, rng, 0.8)
            weight = Fr(rng.choice([10, 11, 12, 13]))
            x = [Fr(rng.randrange(1, 50), rng.randrange(1, 50)) for _ in range(r)]
            xp = [Fr(rng.randrange(1, 50), rng.randrange(1, 50)) for _ in range(r)]
            e = [-x[u] - xp[u] + x[u] * xp[u] for u in range(r)]
            formula = 1 + (sum(e[u] for u in allowed)
                           + sum(e[min(pr)] * e[max(pr)] for pr in pairs)) / weight
            value, number = local_factor(r, allowed, pairs, weight, x, xp)
            assert value == formula
            ones = [Fr(1)] * r
            at_one, _ = local_factor(r, allowed, pairs, weight, ones, ones)
            assert at_one == (weight - len(allowed) + len(pairs)) / weight
            # number of tuples for one prime of the modulus
            assert number == 3 * len(allowed) + 9 * len(pairs)
            assert number <= Fr(15, 2) * r
            cases += 1
    print("local factor K_p and the count of tuples per prime,", cases, "cases: ok")


def check_local_inequalities():
    rng = random.Random(11)
    primes = primes_upto(4000)
    worst = 0.0
    for _ in range(20000):
        r = rng.randint(1, 8)
        p = rng.choice([q for q in primes if q > 12 * r][:80])
        weight = rng.choice([p, p - 1])
        allowed, pairs = random_matching(r, rng, rng.choice([0.0, 0.5, 1.0]))
        cube = rng.random() < 0.5
        if cube:
            delta = 10 ** rng.uniform(-6, -1)
            s = [complex(rng.uniform(0, 1), rng.uniform(-1, 1)) * delta / log(p) for _ in range(r)]
            sp = [complex(rng.uniform(0, 1), rng.uniform(-1, 1)) * delta / log(p) for _ in range(r)]
        else:
            s = [complex(rng.choice([0, rng.uniform(0, 0.1)]), rng.uniform(-1e4, 1e4)) for _ in range(r)]
            sp = [complex(rng.choice([0, rng.uniform(0, 0.1)]), rng.uniform(-1e4, 1e4)) for _ in range(r)]
        e = [-p ** (-s[u]) - p ** (-sp[u]) + p ** (-s[u] - sp[u]) for u in range(r)]
        assert all(abs(t) <= 3 + 1e-9 for t in e)
        k0 = 1 + sum(e) / weight
        kp = 1 + (sum(e[u] for u in allowed)
                  + sum(e[min(pr)] * e[max(pr)] for pr in pairs)) / weight
        assert abs(k0) >= 0.5
        assert abs(kp - k0) <= (3 * r + 4.5 * r) / weight + 1e-9
        assert (3 * r + 4.5 * r) / weight <= 8 * r / (p - 1)
        assert abs(kp / k0 - 1) <= 32 * r / p + 1e-9
        if cube:
            sigma = (weight - len(allowed) + len(pairs)) / (weight - r)
            assert sigma >= 1
            worst = max(worst, abs(kp / k0 / sigma - 1) / (r * delta / p))
    assert worst < 5
    print("local inequalities of Lemma 6, 20000 samples: ok")


def check_singular_factors():
    for p in range(60, 400):
        for k in (2, 3, 7, 50):
            for m in range(0, min(k // 2, 6) + 1):
                first = Fr(p - k + m, p - k)
                for mu in ((0, 1) if m >= 1 else (0,)):
                    second = Fr((p - 1) - (k - 1 - mu) + (m - mu), (p - 1) - (k - 1))
                    assert first == second and first >= 1
    print("equality of the two singular factors: ok")


def check_counting():
    """Propositions 7 and 9 in a model with forms n, n+2, N-n, N-n-6 and
    W = 210. The primes 11 and 13 each divide one cross sum and 17 none."""
    h = [0, 2]
    g = [0, 6]
    w_mod = 2 * 3 * 5 * 7
    test = [11, 13, 17]

    def forms(n, n_big):
        return [n + h[0], n + h[1], n_big - n - g[0], n_big - n - g[1]]

    n_big = None
    for cand in range(10 ** 6, 2 * 10 ** 6):
        sums = [cand - t + x for x in h for t in g]
        if cand % 11 or (cand - 4) % 13 or any(c % 17 == 0 for c in sums):
            continue
        if any(c % 13 == 0 for c in sums if c != cand - 4):
            continue
        if any(c % 11 == 0 for c in sums if c != cand):
            continue
        if all(any(all(v % p for v in forms(n, cand)) for n in range(p)) for p in (2, 3, 5, 7)):
            n_big = cand
            break
    assert n_big is not None
    base = [n for n in range(w_mod) if all(gcd(v, w_mod) == 1 for v in forms(n, n_big))][0]
    matching = {}
    for p in test:
        matching[p] = {frozenset((i, 2 + j)) for i in range(2) for j in range(2)
                       if (n_big - g[j] + h[i]) % p == 0}
    assert matching == {11: {frozenset((0, 2))}, 13: {frozenset((1, 3))}, 17: set()}
    divisors = [1, 11, 13, 17, 143, 187, 221, 2431]
    period = w_mod * 2431
    values = [n for n in range(base, period, w_mod)]
    assert len(values) == 2431
    compatible = 0
    incompatible = 0
    for q in product(divisors, repeat=4):
        good = True
        ell = 1
        for p in test:
            active = frozenset(u for u in range(4) if q[u] % p == 0)
            if active:
                ell *= p
                if not (len(active) == 1 or active in matching[p]):
                    good = False
        hits = sum(1 for n in values if all(v % d == 0 for v, d in zip(forms(n, n_big), q)))
        if good:
            assert hits * ell == 2431
            compatible += 1
        else:
            assert hits == 0
            incompatible += 1
    assert compatible == 180 and compatible + incompatible == MODEL_CHOICES
    # Proposition 9: a prime dividing one form divides another form exactly
    # when the two are matched at that prime
    for n in values[:400]:
        v = forms(n, n_big)
        for p in test:
            for u in range(4):
                if v[u] % p:
                    continue
                for i0 in range(4):
                    if i0 == u:
                        continue
                    same_side = (u < 2) == (i0 < 2)
                    if not same_side and frozenset((u, i0)) in matching[p]:
                        assert v[i0] % p == 0
                    else:
                        assert v[i0] % p != 0
    print("one class or none, all 4096 choices of moduli, and the prime residue: ok")


def check_square():
    rng = random.Random(3)
    for _ in range(1000):
        x1 = Fr(rng.randrange(-99, 99), rng.randrange(1, 9))
        x2 = Fr(rng.randrange(-99, 99), rng.randrange(1, 9))
        assert (x1 + x2) ** 2 - (x1 + 2 * x2) * x1 == x2 ** 2 >= 0
    print("the inequality behind the lower bound: ok")


def tuples_of_diameter_110():
    """All admissible 25-tuples inside {0, 2, ..., 110}. Such a tuple omits a
    class modulo each odd prime up to 23, so it lies in one of the sets found
    here, and each of those sets has exactly 25 elements."""
    found = set()

    def rec(cur, ps):
        if len(cur) < 25:
            return
        if not ps:
            found.add(tuple(cur))
            return
        p = ps[0]
        for r in range(p):
            rec([x for x in cur if x % p != r], ps[1:])

    rec(list(range(0, DIAMETER + 1, 2)), [p for p in primes_upto(23) if p > 2])
    tuples = sorted(found)
    assert all(len(t) == 25 and t[0] == 0 and t[-1] == DIAMETER and admissible(t) for t in tuples)
    return tuples


def allowed_classes(a, b, p):
    """Classes z modulo p for which the forms n+alpha and z-n+beta leave a
    class of n modulo p free."""
    roots = {(-x) % p for x in a}
    return [z for z in range(p) if len(roots | {(z + x) % p for x in b}) < p]


def check_window():
    tuples = tuples_of_diameter_110()
    assert len(tuples) == TUPLES
    small = [p for p in PS if p <= 31]
    large = [p for p in PS if p > 31]
    residues = set()
    used = 0
    pairs = 0
    for a, b in combinations_with_replacement(tuples, 2):
        pairs += 1
        if any(len(allowed_classes(a, b, p)) < p for p in large):
            continue
        assert all(allowed_classes(b, a, p) == allowed_classes(a, b, p) for p in small)
        used += 1
        current = [0]
        mod = 1
        for p in small:
            classes = allowed_classes(a, b, p)
            assert classes
            inv = pow(mod, -1, p)
            current = [x + mod * (((c - x) * inv) % p) for x in current for c in classes]
            mod *= p
        assert mod == PRIMORIAL_31
        residues.update(current)
    assert pairs == PAIRS_ALL and used == PAIRS_USED and len(residues) == RESIDUES
    ordered = sorted(residues)
    spacing = max(max(ordered[i + 1] - ordered[i] for i in range(len(ordered) - 1)),
                  ordered[0] + PRIMORIAL_31 - ordered[-1])
    assert spacing == SPACING
    # every sum of a form n+alpha and a form z-n+beta lies in [z, z+220]
    for a in tuples:
        assert a[0] + a[0] == 0 and a[-1] + a[-1] == 2 * DIAMETER
    # sampled residues against the definition at every prime up to 47
    rng = random.Random(5)
    for z in rng.sample(ordered, 200):
        assert z % 2 == 0
        assert any(all(len({(-x) % p for x in a} | {(z + x) % p for x in b}) < p for p in PS)
                   for a, b in combinations_with_replacement(tuples, 2))
    # the pairs of forms in the paper: N = z + 110 and g = 110 - beta
    z = ordered[0] + 7 * PRIMORIAL_31
    b = tuples[0]
    n = z // 3
    assert sorted(z - n + x for x in b) == sorted((z + DIAMETER) - n - (DIAMETER - x) for x in b)
    assert SPACING + 2 * DIAMETER == WINDOW
    print("Proposition 3:", TUPLES, "tuples,", PAIRS_USED, "pairs,", RESIDUES,
          "residues, largest spacing", SPACING, "window", WINDOW, ": ok")


def main():
    read_source()
    check_constants()
    tup = prime_tuple()
    check_h25()
    c0, g = check_mixed_systems(tup)
    check_matching(tup, g, c0)
    check_local_factor()
    check_local_inequalities()
    check_singular_factors()
    check_counting()
    check_square()
    check_window()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
