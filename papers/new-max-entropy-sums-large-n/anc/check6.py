"""Extra checks for the entropy derivative and related identities. Python 3 + mpmath."""
from fractions import Fraction as Q
from math import comb, prod
from random import Random
from mpmath import mp


def convolve(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        if x:
            for k, y in enumerate(b):
                if y:
                    result[j + k] += x * y
    return result


def power(a, n):
    y = [1]
    for _ in range(n):
        y = convolve(y, a)
    return y


# The reversed pair is Gao's final example. The next row and fourth difference
# come from LH-03, Example 1 and the discussion after Proposition 8.3.
# Integer weights with a common normalizer allow exact comparisons of entropy.
g = [3, 27, 33, 1]
before = [4*x for x in convolve(g, g[::-1])]
after = power([x+y for x, y in zip(g, g[::-1])], 2)
assert sum(before) == sum(after)
assert prod(x**x for x in before) < prod(x**x for x in after)
row = convolve(power([1, 0, 1], 2), [0, 2, 1, 2])[1::3]
assert row == [2, 2, 2]
diff = [1, -4, 6, -4, 1]
assert all(sum(w*k**j for k, w in enumerate(diff)) == 0 for j in range(3))
assert prod(Q(comb(4, k), 16)**(-w) for k, w in enumerate(diff)) == Q(32, 27)**2
print("EXACT independent reflection lowers entropy, three equal row masses, fourth difference")

# LH-03 (20) and the bias estimate after averaging all cuts.
rng = Random(1631)
cases = 0
for r in range(2, 51):
    for y in range(1, r):
        bracket = Q(0)
        for ell in range(r):
            j = (ell+y) % r
            displacement = int(ell+y >= r)-Q(1, 2)+Q((ell == 0)-(j == 0), 2)
            change = displacement**2 - Q(1, 4)
            assert change == (-Q(1, 4) if j == 0 or ell == 0 else 0)
            bracket += change
        assert 2*bracket/r == -Q(1, r)
        masses = [rng.randrange(0, 10) for _ in range(r+1)]
        masses[0] += 1
        a = Q(masses[-1], masses[0]+masses[-1])
        t = Q(sum(masses[1:-1]), sum(masses))
        cuts = [Q(sum(masses[:k+1]), sum(masses)) for k in range(r)]
        assert all(abs(v - (1-a)) <= t for v in cuts)
        assert (a-Q(1, 2))**2 <= 2*t*t + 2*sum((v-Q(1, 2))**2 for v in cuts)/r
        cases += 1
print("EXACT two exceptional rows and averaged endpoint-bias inequality", cases)

# Adding q equiprobable subcells to the short alphabet repeats each count q times.
count = 0
for n in (2, 3, 6):
    for r in range(2, 9):
        laws = [[rng.randrange(1, 10) for _ in range(r+1)] for _ in range(n-1)]
        laws.append([rng.randrange(1, 10) for _ in range(r)])
        reference = [1]
        for law in laws:
            reference = convolve(reference, law)
        for q in (2, 3, 7):
            out = [1]
            for law in laws[:-1]:
                out = convolve(out, [law[i//q] if i % q == 0 else 0 for i in range(r*q+1)])
            out = convolve(out, [x for x in laws[-1] for _ in range(q)])
            assert out == [x for x in reference for _ in range(q)]
            count += 1
print("EXACT disjoint short-grid refinement", count)


def fair(j):
    return [mp.mpf(comb(j, k))/2**j for k in range(j+1)]


def entropy(p):
    return -mp.fsum(x*mp.log(x) for x in p if x)


# Direct derivative of the actual output entropy. The comparison formula uses
# no convolution. Test every interior location, including the sole one at r=2.
mp.dps = 85
count = 0
scaled = []
for n in (2, 3, 4, 5, 9, 18, 39, 96, 160):
    an, am = (mp.exp(entropy(fair(j))) for j in (n, n-1))
    K = fair(n-2)
    expected = mp.fsum(x*mp.log1p(1/mp.mpf(i+1)) for i, x in enumerate(K))
    assert 1/mp.mpf(n) <= expected <= 2/mp.mpf(n-1)
    for r in (2, 3, 4, 5, 8, 13, 21):
        Z = an+(r-1)*am
        core = [an/(2*Z)] + [am/Z]*(r-1) + [an/(2*Z)]
        rest = convolve([K[i//r] if i % r == 0 else 0 for i in range((n-2)*r+1)], core)
        p = convolve(rest, [mp.mpf('0.5')] + [0]*(r-1) + [mp.mpf('0.5')])
        assert abs(entropy(p)-mp.log(Z)) < mp.mpf('1e-72')
        score = [mp.log(x) for x in p]
        for y in range(1, r):
            slope = mp.fsum(x*(score[i+y]-score[i]) for i, x in enumerate(rest))
            predicted = am*expected/(2*Z)
            assert abs(slope-predicted) < mp.mpf('1e-72') and slope > 0
            scaled.append(n*r*slope)
            count += 1
print("FLOAT direct derivative against simplified log formula", count,
      "at", mp.dps, "digits, n*r*slope range", mp.nstr(min(scaled), 8), mp.nstr(max(scaled), 8))


def fl(p):
    return mp.mpf(p.numerator)/p.denominator


def circle_g(x, r):
    return Q((x % r)*(r-(x % r)), r*r)


def independent_diff(p, r):
    # Fold before taking independent differences.
    residue = [sum(p[j::r]) for j in range(r)]
    return sum(x*y*circle_g(i-j, r) for i, x in enumerate(residue) for j, y in enumerate(residue))


# The input U[0,1] gives an exactly constant density on every cell
# even for arbitrary sparse and asymmetric grid laws on the other inputs.
count = 0
for m in (1, 2, 3, 4, 7):
    for r in (2, 3, 4, 7, 12):
        for trial in range(10):
            laws = []
            for i in range(m):
                w = [rng.randrange(10) if rng.randrange(3) else 0 for _ in range(r+1)]
                if trial == 0:
                    w = [1]+[0]*(r-1)+[1]
                if trial == 1:
                    w = [0]*r+[1]
                if not sum(w):
                    w[0] = 1
                laws.append([Q(a, sum(w)) for a in w])
            Y = [Q(1)]
            for law in laws:
                Y = convolve(Y, law)
            output = convolve(Y, [Q(1, r)]*r)
            mu = [sum(Q(k, r)*x for k, x in enumerate(u)) for u in laws]
            bias = sum((t-Q(1, 2))**2 for t in mu)
            A = sum(x*circle_g(k, r) for law in laws for k, x in enumerate(law))
            gY = sum(x*circle_g(k, r) for k, x in enumerate(Y))
            pos = sum(Q(k % r, r)*x for k, x in enumerate(Y))
            f2 = Q(0)
            for j in range(r):
                assert sum(output[j::r]) == Q(1, r)
                f = sum(x for k, x in enumerate(Y) if k % r > j)-pos
                assert sum(k*x*r for k, x in enumerate(output[j::r])) == sum(mu)+f
                f2 += f*f/r
            cdf = sum((sum(u[:j+1])-Q(1, 2))**2/r for u in laws for j in range(r))
            diffY = independent_diff(Y, r)
            diffs = sum(independent_diff(u, r) for u in laws)
            assert f2 == gY-diffY/2 and cdf == bias+A-diffs/2
            lhs = bias+2*(A-gY)+8*f2
            assert lhs >= bias+2*A-diffY >= cdf
            gap = entropy(fair(m))+mp.log(r)-entropy(map(fl, output))
            assert 4*m*gap + mp.mpf('1e-73') >= fl(lhs)
            pair_loss = Q(0)
            for k in range(1, r//2+1):
                N = [Q(1)]
                for u in laws:
                    a = sum((x*y for i, x in enumerate(u) for j, y in enumerate(u)
                             if min(abs(i-j), r-abs(i-j)) >= k), Q(0))
                    N = convolve(N, [1-a, a])
                    assert a <= 2*sum(u[(k+1)//2:r+1-(k+1)//2])
                pair_loss += sum((j//2)*x for j, x in enumerate(N))/r
            assert 0 <= pair_loss <= diffs-diffY
            count += 1
print("EXACT conditional means, variance identities and pair loss, FLOAT entropy check", count)
