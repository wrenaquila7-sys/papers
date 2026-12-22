"""Exact companion calculations for Isoperimetry for polytopes with d+2 facets.

Run python3 anc/replay.py with Python 3.9 or later. Only the standard library
is used. There are no input files other than main.tex. The digest binds the
entire printed source, including constants written out in words. The algebra
and finite examples below are independent of the digest. The proofs of the
geometric and analytic arguments are in the paper.
"""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import accumulate, product
from math import factorial
from pathlib import Path
import re


SOURCE = "a12a86590b9bc204e4380d0b2532ad93044eccadf5fabac7218a00e09049d2fa"


def read_source():
    raw = (Path(__file__).resolve().parent.parent / "main.tex").read_bytes()
    if sha256(raw).hexdigest() != SOURCE:
        raise SystemExit("FAIL: main.tex differs from the text bound to this replay")
    assert raw.endswith(b"\n") and b"\r" not in raw and bytes([59]) not in raw
    text = raw.decode("ascii")
    for part in (
        r"\frac{S(K)^d}{d^d V(K)^{d-1}}\ge M_d",
        r"\frac{j^{j/2}(j+1)^{(j+1)/2}}{j!}",
        r"T_jT_l T_d/T_{j+l}",
        r"\gamma_n=\sqrt{\frac{n+1}{n-1}}",
        r"\frac1{(d+1)(1+x_i^2)}",
        r"\frac{1-u^2}{D_z^2}",
        r"(2-\nu)F(0)",
        r"(1+z^2)F'(z)=\frac{2}{r+1}",
        r"(1-2\epsilon^{-2})",
        r"k(-\operatorname{sgn}(z)t)",
        r"\frac{2z}{(1+z^2)^2}",
        r"\frac{t^2}{1-t^2}",
        r"(a+1)(b+1)\sin(2\psi-2\theta)",
        r"(2\pi)^{-d/2}T_aT_b",
        r"D_{a+1}(t)D_{b+1}(t)",
        r"C_{a+1}\oplus C_{b+1}",
    ):
        assert part in text, part
    return text


# Sparse polynomials with integer coefficients. A sorted string represents
# a monomial in single-letter indeterminates. All denominators in identities
# are cleared before comparison. The zero polynomial has no terms.
class P:
    def __init__(self, data):
        if isinstance(data, int):
            data = {"": data}
        if isinstance(data, str):
            data = {data: 1}
        self.c = {k: v for k, v in data.items() if v}

    def __eq__(self, other):
        return self.c == poly(other).c

    def __neg__(self):
        return P({k: -v for k, v in self.c.items()})

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return -self + other

    def __add__(self, other):
        out = self.c.copy()
        for k, v in poly(other).c.items():
            out[k] = out.get(k, 0) + v
        return P(out)

    __radd__ = __add__

    def __mul__(self, other):
        out = {}
        for k, v in self.c.items():
            for l, w in poly(other).c.items():
                m = "".join(sorted(k + l))
                out[m] = out.get(m, 0) + v*w
        return P(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out = P(1)
        for _ in range(n):
            out *= self
        return out

    def diff(self, x):
        name, = x.c
        assert len(name) == 1 and x.c[name] == 1
        return P({m.replace(name, "", 1): a*m.count(name)
                  for m, a in self.c.items() if name in m})

    def positive(self):
        # Strict on the positive orthant.
        return bool(self.c) and all(v > 0 for v in self.c.values())


def poly(x):
    return x if isinstance(x, P) else P(x)


def algebra():
    x, y, u, v, r, b, a, d, t = map(P, "xyuvrbadt")
    assert (x*y - y*x) == 0 and (x**3*y).diff(x) == 3*x*x*y
    assert not (1-x).positive() and not P(0).positive()

    # Variation of a cut: the length for an interval [a,b] is 1-Lipschitz.
    # Its three linear pieces meet at a and b and have slopes 0,1,0.
    assert tuple(z.diff(x) for z in (P(0), x-a, b-a)) == (0, 1, 0)
    for a0, b0, s0, t0 in product(range(-3, 4), repeat=4):
        def length(t):
            return max(0, min(t, b0)-a0)
        assert abs(length(t0)-length(s0)) <= abs(t0-s0)
    # Diagonal of the complementary projection, and the moving mean.
    assert d*a+a+(d+1)*a*x*x == (d+1)*a*(1+x*x)
    assert (1+x*x)*(d+1)*a*(1-b)-1 == ((1+x*x)*(d+1)*a-1)*(1-b)-b
    # A possible singleton sign is excluded by positive weighted gaps:
    # 1-u_i.u_j = |u_i-u_j|^2/2 for unit vectors.
    assert 2*(1-t) == 1-2*t+1
    assert (a*x*x+b*y*y).positive()
    # Radial functions for two lists with maxima A,B >= 1/R.
    # The bound |1/A-1/B| <= R^2 |A-B| reduces to R^2 A B >= 1.
    # Write R A = 1+a and R B = 1+b for a,b >= 0.
    assert ((1+a)*(1+b)-1).positive()
    # Integrate the sections of the cone over the unit (n-1)-ball.
    # In height fraction x from its apex the area scales by x^(n-1).
    for n in range(2, 20):
        assert (x**n).diff(x) == n*x**(n-1)
        for h in (Q(1), Q(3, 2), Q(10**6)):
            assert 0 < h/n < (h+1)/n

    # D = 1 - vz, N = z + v with v = iu. Use x for z and y for a second node.
    D, N = 1-v*x, x+v
    Dy, Ny = 1-v*y, y+v
    assert D+x*N == 1+x*x
    assert N.diff(x)*D-N*D.diff(x) == 1+v*v
    assert N.diff(v)*D-N*D.diff(v) == 1+x*x
    assert D*D+N*N == (1+x*x)*(1+v*v)
    assert N*Dy-Ny*D == (x-y)*(1+v*v)
    assert D*Dy+N*Ny == (1+x*y)*(1+v*v)
    assert (1-v*x)*(1+v*x) == 1-v*v*x*x
    # |1-u^2|/(1+u^2*x^2) <= 1+u^2. Both gaps have nonnegative coefficients.
    bound = (1+u*u)*(1+u*u*x*x)
    assert (bound-(1-u*u)).positive() and (bound+(1-u*u)).positive()
    # |u|>=1, s>=4: u^(2-s) -> 0 and u^(2-s) is integrable.
    assert 2-4 < -1
    # Integration by parts for F(0) and the log derivative for the slope.
    assert (v*v).diff(v) == 2*v and x*v*v == v-v*D
    assert 1-D == v*x and 1-(1+x*x) == -x*x
    assert ((4+a)-2).positive()             # s-2 for s=4+a
    assert x*(1+x*x) == x*D+x*x*N
    # lambda is represented by b. Multiply the slope equation by 1+x^2.
    lhs = 1+x*x*(b-1)+r*x*x*(b-1)-(1+x*x-r*x*x)
    assert lhs == x*x*((r+1)*b-2)
    assert (r+1).positive() and (1+x*x).positive() and (x*x).positive()
    assert ((r+1)*b-2).diff(b) == r+1

    # Laplace rule and second differences. Set epsilon=1/(1+a), a>0.
    assert (2*(1+a)**2-1).positive()
    assert 2*(1+a)**2 + 1-2*(1+a)**2 == 1
    assert (t+x)**2-2*t*t+(t-x)**2 == 2*x*x
    assert (1+b*b).positive()                 # leading tail factor
    assert (a*u-t*u).diff(u) == a-t           # rescaled transform
    # For t=a*s, a=|z|, the inverse density factor is t/a^2.
    assert (a*t).diff(t)*a*t == t*a*a and (a*a).positive()

    # Homogeneous divided differences. E+x/(1+x^2) = F/(1+x^2).
    assert v*Dy-v*D == v*v*(x-y)
    assert v*(1+x*x)+x*D == N
    assert x*(1+y*y)-y*(1+x*x) == (x-y)*(1-x*y)
    assert x*(1-x*x)+x*(1+x*x) == 2*x
    assert x == (x-y)+y                      # log derivative of I
    assert ((1+x*x)**2).positive()            # (I G)' has the sign of I

    # Pyramid section, side centroid, support and gamma, all squared.
    assert (d*d-1) == (d-1)*(d+1)
    assert (d-1)**2*(d+1) == (d*d-1)*(d-1)
    assert -d+(d-1) == -1
    # The normal at a lifted side has support -1/d+(d+1)/d.
    assert -1+(d+1) == d
    assert d+t == t-(-d)
    assert ((2+a)**2-1).positive()
    # Log derivative of R_x after clearing 2*x*(x+1)*(x-1).
    h = (x-1)*(x+1)
    assert 2*x*(x-1)-2*h + x*(x-1)*((x-1)-(x+1)) == -2*h
    # artanh(t)-t has derivative t^2/(1-t^2). On 0<t<1 use t=1/(1+a).
    assert (1-t)+(1+t)-2*(1-t*t) == 2*t*t
    assert ((1+a)**2-1).positive()
    assert ((1+a)**2).positive()
    # d=3+2a or 4+2a with integral a >= 0. In either case ceil(d/2)=2+a.
    for n in (3+2*a, 4+2*a):
        assert (n-(2+a)).positive() and ((2+a)-1).positive()
    # A transfer from l=j+2+a uses 2 <= j+1 < l and j+l unchanged.
    j = 1+b
    l = j+2+a
    assert (l-(j+1)).positive() and (j+1)+(l-1) == j+l
    # sin(2 psi - 2 theta) in tangent coordinates.
    assert 2*y*(1-x*x)-2*x*(1-y*y) == 2*(y-x)*(1+x*y)
    # If x*y=-1/(d+1), then (d+1)*(1+x*y)=d>0.
    assert (d+1)-1 == d and d.positive()
    assert (x+1)*(y+1) == x*y+x+y+1
    # For positive a,b, after reversing the sign of the second angle:
    # tan(theta)=b/sqrt(ab(d+1)), tan(psi)=-a/sqrt(ab(d+1)), d=a+b.
    k = a+b+1
    assert (a*k+b)*(b*k+a) == (a+1)*(b+1)*(a+b)**2
    assert (a+b).positive() and (a*b*k).positive()
    # Orbit codimension in the list space for d >= 2.
    assert 2*(d+2)*(d-1)-d*(d-1) == (d-1)*(d+4)
    assert ((1+a)*(6+a)).positive()
    print("PASS exact polynomial identities and sign decompositions")


def T2(j):
    """Square of the inradius-one volume from the edge determinant."""
    assert j >= 1
    gram_det = (j*(j+1))**j * (j+1)
    assert gram_det == j**j * (j+1)**(j+1)
    return Q(gram_det, factorial(j)**2)


def R2(n):
    assert n >= 2
    return Q(n+1, n)**2 * Q(n+1, n-1)**(n-1)


def M2(n):
    return T2(n//2)*T2((n+1)//2)


def volumes(text):
    # The four rows and the displayed conclusions are taken from the source.
    data = re.findall(r"^ *\((\d+),(\d+)\)&(\d+)&([0-9/]+)", text, re.M)
    rows = {(int(i), int(j), int(k)): Q(v) for i, j, k, v in data}
    want = {(i, j, 4-i-j): T2(i)*T2(j)*T2(4)/T2(i+j)
            for i in range(1, 4) for j in range(i, 5-i)}
    assert len(data) == 4 and rows == want
    volume = int(re.search(r"unit inradius is \$(\d+)\$", text)[1])
    quotient = int(re.search(r"S\^4/V\^3\\ge(\d+)", text)[1])
    assert volume**2 == M2(4) == min(rows.values()) and volume > 0
    assert quotient == 4**4*volume == (4*volume)**4//volume**3
    assert M2(2) == 4**2 and M2(3) == 6**2*3
    assert T2(1) == 2**2 and T2(2) == 3**2*3

    # Exact examples of the induction. No floating point powers or logarithms.
    stop = 128
    t = [None]+[T2(i) for i in range(1, stop+1)]
    R = [None, None]+[R2(i) for i in range(2, stop+1)]
    transfers = 0
    for d in range(2, stop+1):
        assert R[d] == t[d]/t[d-1]
        assert t[d] > M2(d)
        assert Q(1, d) < 1 and Q(1, d) > 0
        assert 1-Q(1, d)**2 > 0
        assert Q(1, d+1) == Q(1, d)*Q(d, d+1)
        g2 = Q(d+1, d-1)
        assert g2 == (1+Q(1, d))**2/(1-Q(1, d*d))
        assert Q(d-1, d)**2*g2 == 1-Q(1, d*d)
        assert 1+Q(-d, d) == 0 and 1+Q(-d-1, d) < 0
        if d >= 3:
            m = (d+1)//2
            assert 2 <= m < d and R[d] > R[d-1]
            assert M2(d)/M2(d-1) == R[m] < R[d]
        for j in range(1, d):
            l = d-j
            assert t[j]*t[l] >= M2(d)
            assert (t[j]*t[l] == M2(d)) == (abs(j-l) <= 1)
            if j+1 < l:
                assert t[j+1]*t[l-1]/(t[j]*t[l]) == R[j+1]/R[l] < 1
                transfers += 1
    assert transfers > 0 and (T2(2)**2)/(T2(1)*T2(3)) == Q(243, 256)
    # All products, every permissible number of lifts, both orders of blocks.
    count = 0
    for n in range(2, 35):
        for j in range(1, n):
            l = n-j
            vol2 = t[j]*t[l]
            for d in range(n, 35):
                if d > n:
                    vol2 *= R[d]
                assert vol2 == t[j]*t[l]*t[d]/t[n] >= M2(d)
                assert (vol2 == M2(d)) == (n == d and abs(j-l) <= 1)
                count += 1
    print("PASS printed volume table and inequalities,", transfers,
          "strict transfers,", count, "successive volumes")


def dot(a, b):
    assert len(a) == len(b)
    return sum(x*y for x, y in zip(a, b))


def stationary(j, l, d):
    # Build the Gram matrix by geometry. Lift through the prescribed pyramids.
    n = j+l
    assert j > 0 and l > 0 and d >= n
    groups = [0]*(j+1)+[1]*(l+1)
    B = [l]*(j+1)+[-j]*(l+1)
    scale2 = Q(1, j*l*(n+1))                  # x_i = B_i * sqrt(scale2)
    p = [Q(j, n*(j+1))]*(j+1)+[Q(l, n*(l+1))]*(l+1)
    G = []
    for i, g in enumerate(groups):
        k = [j, l][g]
        row = [Q((k+1)*int(i == r)-int(g == h), k)
               for r, h in enumerate(groups)]
        assert sum(row) == 0
        G.append(row)
    # The two regular Gaussian covariance blocks. Their eigenvalues on
    # the constant line and on the zero-sum space are 0 and (k+1)/k.
    for i, g in enumerate(groups):
        k = [j, l][g]
        for r, row in enumerate(G):
            assert dot(G[i], row) == Q(k+1, k)*G[i][r]
        assert sum(p[h] for h, a in enumerate(groups) if a == g) == Q(k, n)
        assert 1+Q(1, k) > 0 and 1-k*Q(1, k) == 0
        assert (k+1)-1 == k
    assert (j+1)+(l+1) == n+2 and j+l == n
    # Relative area of a lifted side from its base (d-2)-area,
    # height sqrt((d+1)^2 + gamma^2), and pyramid volume factor.
    for k in range(n+1, d+1):
        q = Q(1, k)
        g2 = Q(k+1, k-1)
        h2 = (k+1)**2+g2
        assert g2**(k-2)*h2/(k*k*R2(k)) == Q(k, k+1)**2
        assert g2**(k-1)/(k*k*R2(k)) == Q(1, k+1)**2
        assert (k-1)*Q(-1, k-1) == -1
        G = [[q*q+(1-q*q)*x for x in row]+[-q] for row in G]
        G.append([-q]*len(G)+[Q(1)])
        p = [x*Q(k, k+1) for x in p]+[Q(1, k+1)]
        B.append(0)

    # Test the projection, centroidal balance, the whole slack plane and
    # the strict contact inequalities, including all zero coefficients.
    assert len(G) == d+2 == len(p) == len(B)
    assert sum(p) == 1 and min(p) > 0 and dot(B, p) == 0
    assert sum(a*a*b for a, b in zip(B, p))*scale2*(d+1) == 1
    assert min(sum(x > 0 for x in B), sum(x < 0 for x in B)) >= 2
    assert len(B)*dot(B, B)-sum(B)**2 > 0      # coarea denominator squared
    for i, row in enumerate(G):
        assert row[i] == 1
        assert (d+1)*p[i]*(1+B[i]**2*scale2) == 1
        assert dot(row, p) == 0
        slack = [a*(1-g) for a, g in zip(p, row)]
        assert sum(slack) == 1 and dot(slack, B) == 0
        for h, g in enumerate(row):
            assert (d*g+1+(d+1)*scale2*B[i]*B[h])*p[h] == int(i == h)
            if i != h:
                assert g < 1 and slack[h] > 0 and 2-2*g > 0
            else:
                assert slack[h] == 0
            assert d*sum(a*x*y for a, x, y in zip(p, row, G[h])) == g
    assert sum(x != 0 for x in B) >= 4

    # First two conditional moments from a gamma total and a uniform split
    # within each of the two blocks. Extra zero entries stay exponential.
    assert Q(factorial(d+1), factorial(d)) == d+1
    for i, h in ((j, l), (l, j)):
        c = Q(i, n)
        x2 = h*h*scale2
        mu = (n+1)*c/(i+1)
        mu2 = 2*c*c*(n+1)*(n+2)/((i+1)*(i+2))
        assert mu == 1/(1+x2)
        # [D_x^-2] = E[Y_i^2 | x.Y=0]/2.
        assert 1+((1+x2)**2*mu2/2-1)/x2 == Q(2, i+2) > 0

    # The angular determinant at the product, squared, using x*y=-1/(n+1).
    X, Y = l*l*scale2, j*j*scale2
    assert X*Y == Q(1, (n+1)**2)
    cosfactor = 1-j*l*scale2
    det2 = ((j+1)*(l+1)*2*cosfactor/((1+X)*(1+Y)))**2*(j+l)**2*scale2
    assert det2 == 4*j*l*(n+1) > 0
    assert n*(n-1)//2 == sum(range(n))
    assert (n+2)*(n-1) > n*(n-1)//2
    assert Q(1, 1+X) > 0 and Q(1, 1+Y) > 0


def geometry():
    count = 0
    for d in range(2, 10):
        for n in range(2, d+1):
            for j in range(1, n//2+1):
                stationary(j, n-j, d)
                count += 1
    print("PASS", count, "exact stationary Gram matrices, moments and Jacobians")


def tail(B, sign):
    """Density at sign*t for t>0 as a sum of polynomial times exponential.

    Expand prod (1-v*b)^-1 at the pole 1/b in the coordinate z=1-v*b.
    The coefficient of z^-k multiplies a gamma density of shape k.
    """
    answer = {}
    for b in set(B):
        if b*sign <= 0:
            continue
        m = B.count(b)
        f = [Q(1)]+[Q(0)]*(m-1)
        for a in B:
            if a == b:
                continue
            # Multiply by b/(b-a+a*z), modulo z^m.
            g = []
            for val in f:
                g.append((b*val-a*(g[-1] if g else 0))/(b-a))
            f = g
        c = [f[m-1-j]/(factorial(j)*abs(b)**(j+1)) for j in range(m)]
        answer[Q(1, abs(b))] = c
    assert answer and answer[min(answer)][-1] > 0
    return answer


def derivative(rate, coeff):
    return [(j+1)*a-rate*b for j, (a, b) in
            enumerate(zip(coeff[1:]+[Q(0)], coeff))]


def density0(B):
    return sum(c[0] for c in tail(B, 1).values())


def density_case(B, scale2, critical):
    # B is integral, x_i = sqrt(scale2)*B_i. The test argument is
    # sqrt(scale2)*X. The common density scaling cancels in ratios.
    assert scale2 > 0 and sum(a != 0 for a in B) >= 4
    tails = {sign: tail(B, sign) for sign in (-1, 1)}
    moments = {}
    for sign, expansion in tails.items():
        sums = [Q(0)]*3
        for rate, c in expansion.items():
            assert rate > 0
            for i in range(3):
                sums[i] += c[0]*sign**i
                c = derivative(rate, c)
        moments[sign] = sums
    assert moments[1] == moments[-1]
    h, hp, hpp = moments[1]
    assert h > 0
    s = sum(x != 0 for x in B)
    # The integral of (v^2 H)' on the Fourier line, including nonsolutions.
    assert (2-s)*hp == sum((density0(B+[a])-h)/a for a in B if a)
    if critical:
        assert hp == 0
        assert sum(Q(x, 1)/(1+scale2*x*x) for x in B) == 0
        assert sum(scale2*x*x/(1+scale2*x*x) for x in B) == 1

    for X in sorted(set(B+[0, 1, -1, 2, -2, Q(1, 3), Q(-1, 3)])):
        if not X:
            Fprime = 1+hpp/(h*scale2)
        else:
            # Fourier ratios by adding gamma factors, with a possible repeated pole.
            one = density0(B+[X])/h
            two = density0(B+[X, X])/h
            Fprime = two+(two-2*one+1)/(scale2*X*X)
            # Independently integrate the reflected h+h'' polynomials.
            total = Q(0)
            for rate, c in tails[-1 if X > 0 else 1].items():
                second = derivative(rate, derivative(rate, c))
                for j, (a, b) in enumerate(zip(c, second)):
                    total += ((a+b/scale2)*abs(X)**j*factorial(j+1)
                              / (1+rate*abs(X))**(j+2))
            assert total == h*Fprime
            if critical and X in B:
                assert one == 1/(1+scale2*X*X)
                assert (1+scale2*X*X)*Fprime == Q(2, B.count(X)+1) > 0
        if sorted(b for b in B if b) == [-1, -1, 1, 1] and scale2 == Q(1, 3):
            x = Q(abs(X))
            assert Fprime == 2*(3*x-1)/(1+x)**3
            assert (Fprime == 0) == (x == Q(1, 3))
    return hp


def sign_count(a):
    a = [x for x in a if x]
    return sum(x*y < 0 for x, y in zip(a, a[1:]))


def variation():
    # Discrete version of both orientations of the cumulative integral,
    # allowing zero masses, exact cancellation and zeros of partial sums.
    trials = 0
    for a in product(range(-2, 3), repeat=6):
        for b in [a, a[::-1]]:
            assert sign_count(b) == sign_count(a)
            assert sign_count(accumulate(b)) <= sign_count(b)
            weighted = [x*(2**i) for i, x in enumerate(b)]
            assert sign_count(weighted) == sign_count(b)
            assert sign_count(accumulate(weighted)) <= sign_count(b)
            trials += 1
        assert sign_count(a[:3])+sign_count(a[3:]) <= sign_count(a)
        for i in range(1, len(a)):
            if a[i-1]*a[i] < 0:
                b = [x*(2*i-1-2*j) for j, x in enumerate(a)]
                assert sign_count(b) == sign_count(a)-1
    assert sign_count([1, -2, 1]) == 2
    assert sign_count([1, -3, 4, -3, 1]) == 4
    # An altered differential operator need not obey the two-zero bound.
    # Signed rates +/-1,+/-2,+/-3 and h+4h''+h'''' give two crossings
    # on each side. The argument z of the Laplace transform is positive.
    for sign in [-1, 1]:
        terms = tail([6, -6, 3, -3, 2, -2], sign)
        # The integer scales above are multiplied by 1/6.
        vals = []
        for z in [1, 2, 8]:
            vals.append(sum(c[0]*(1+4*(6*r)**2+(6*r)**4)/(z+6*r)**2
                            for r, c in terms.items()))
        assert vals[0] > 0 > vals[1] and vals[2] > 0
    print("PASS", trials, "partial sum tests, Laplace sign steps and controls")


def densities():
    cases = 0
    for j in range(1, 6):
        for l in range(j, 9):
            B = [l]*(j+1)+[-j]*(l+1)
            for zeros in [0, 3]:
                density_case(B+[0]*zeros, Q(1, j*l*(j+l+1)), True)
                cases += 1
    # With the wrong scale the conditional moment test fails.
    B = [1, 1, -1, -1]
    assert Q(3, 2)*density0(B+[1])/density0(B)-1 == Q(1, 8)
    nonsymmetric = [[-2, -1, 1, 3], [-3, -2, -1, 0, 2, 3, 5],
                    [-5, -4, -2, 1, 2, 4, 5], [-4, -4, 0, 1, 2, 2]]
    for B in nonsymmetric:
        assert density_case(B, Q(1), False) != 0
    print("PASS", cases, "stationary exponential laws and four asymmetric controls")


def hessian(j, l):
    """Independent small examples by differentiating the facet integral.

    Use zero-sum coordinates in each block of k+1 unit simplex normals.
    A tangent velocity on facet i has coefficient i zero in its own block.
    The metric on a block is (k+1)/k times the coordinate metric.

    Project the moving facet i back along its old unit normal, with zero
    first variation of area. On a ridge ij the projected domain boundary
    moves at (g_ij v_i.y - v_j.y)/sin(angle_ij), by differentiating
    u_j.y=1 while moving y by -(v_i.y)u_i. Differentiating the negative
    integral in (5) along great circles adds area_i |v_i|^2 from u_i''.
    Divide the whole Hessian by volume. Ridge moments are uniform moments
    on products of lower-dimensional faces, including points.
    """
    d = j+l
    blocks = (list(range(j+1)), list(range(j+1, d+2)))
    group = [0]*(j+1)+[1]*(l+1)
    n = (j, l)
    area = [Q(n[g], n[g]+1) for g in group]
    basis = []
    for i in range(d+2):
        for g, block in enumerate(blocks):
            free = [p for p in block if p != i]
            for p in free[1:]:
                basis.append((i, g, {p: 1, free[0]: -1}))
    assert len(basis) == (d+2)*(d-1)

    def ridge(i, h):
        # Return g_ih and area_ih / (volume * sin(angle_ih)).
        if group[i] != group[h]:
            return Q(0), area[i]*area[h]
        k = n[group[i]]
        return Q(-1, k), area[i]*Q(k-1, k+1)

    def moment(i, h, f, g, v, w):
        # At the vertex opposite p, a velocity in its block evaluates to
        # -(k+1)*v[p]. For a uniform m-vertex simplex, the matrix of
        # barycentric second moments is (I + 11^T)/(m*(m+1)).
        def values(b, u):
            return [-(n[b]+1)*u.get(p, 0) for p in blocks[b] if p not in (i, h)]
        x = values(f, v)
        y = values(g, w)
        assert len(x) > 0 and len(y) > 0
        if f != g:
            return Q(sum(x)*sum(y), len(x)*len(y))
        return Q(sum(x)*sum(y)+dot(x, y), len(x)*(len(x)+1))

    def entry(row, col):
        i, f, v = row
        h, g, w = col
        if i != h:
            _, weight = ridge(i, h)
            if not weight:
                return Q(0)
            return weight*moment(i, h, f, g, v, w)
        value = Q(0)
        if f == g:
            value = area[i]*Q(n[f]+1, n[f])*sum(v[p]*w.get(p, 0) for p in v)
        for h in range(d+2):
            if h == i:
                continue
            cosine, weight = ridge(i, h)
            if cosine*weight:
                value -= cosine*weight*moment(i, h, f, g, v, w)
        return value

    H = [[entry(x, y) for y in basis] for x in basis]
    assert H == [list(row) for row in zip(*H)]
    # Exact symmetric elimination. A zero pivot must have zero row and
    # column in the remaining matrix, otherwise the form is indefinite.
    nullity = 0
    for i, row in enumerate(H):
        pivot = row[i]
        assert pivot >= 0
        if not pivot:
            assert not any(row[i:])
            nullity += 1
            continue
        for b in range(i+1, len(H)):
            multiple = H[b][i]/pivot
            for c in range(i+1, len(H)):
                H[b][c] -= multiple*row[c]
    assert nullity == d*(d-1)//2
    return nullity


def main():
    if not __debug__:
        raise SystemExit("FAIL: run with assertions enabled")
    text = read_source()
    print("PASS source binding and formula anchors")
    algebra()
    volumes(text)
    geometry()
    nullities = [hessian(d//2, (d+1)//2) for d in range(2, 8)]
    print("PASS exact volume Hessians in dimensions 2 to 7, nullities", nullities)
    densities()
    variation()
    print("PASS all companion calculations")


if __name__ == "__main__":
    main()
