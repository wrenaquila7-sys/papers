"""Scalar certificate for the four-dimensional polytope inequalities.

Run with python3 -I -B anc/certificate.py (Python 3.8 or later).
Keep main.tex alongside the anc directory for the printed enclosures.
All bounds use integer arithmetic. The only imports are standard library.
"""
from math import comb, factorial, isqrt
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S = 10**140


class I:
    """Closed interval [l/S,h/S] with outward rounding."""

    __slots__ = 'l', 'h'

    def __init__(self, l, h):
        assert type(l) is type(h) is int and l <= h
        self.l, self.h = l, h

    def __neg__(x):
        return I(-x.h, -x.l)

    def __add__(x, y):
        if type(y) is int:
            return I(x.l + y*S, x.h + y*S)
        return I(x.l + y.l, x.h + y.h)

    __radd__ = __add__

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return (-x) + y

    def __mul__(x, y):
        if type(y) is int:
            return I(x.l*y, x.h*y) if y >= 0 else I(x.h*y, x.l*y)
        if x.l >= 0 and y.l >= 0:
            return I(x.l*y.l//S, -((-x.h*y.h)//S))
        p = (x.l*y.l, x.l*y.h, x.h*y.l, x.h*y.h)
        return I(min(p)//S, -((-max(p))//S))

    __rmul__ = __mul__

    def inv(x):
        assert x.l*x.h > 0
        return I(S*S//x.h, -((-S*S)//x.l))

    def __truediv__(x, y):
        if type(y) is int and y > 0:
            return I(x.l//y, -((-x.h)//y))
        return x*iv(y).inv()

    def __rtruediv__(x, y):
        return x.inv()*y

    def sqrt(x):
        assert x.l >= 0
        return I(isqrt(x.l*S), 1 + isqrt(x.h*S))

    def __pow__(x, n):
        assert type(n) is int and n >= 0
        if not n:
            return iv(1)
        z = x**(n//2)
        return z*z*x if n % 2 else z*z

    def __repr__(x):
        base = 10**18

        def show(z):
            units, decimals = divmod(abs(z), base)
            return ('-' if z < 0 else '') + f'{units}.{decimals:018d}'

        return '[' + show(x.l*base//S) + ',' + show(-((-x.h*base)//S)) + ']'


def iv(x):
    if type(x) is I:
        return x
    assert type(x) is int
    return I(S*x, S*x)


def rat(n, d):
    return iv(n)/d


def positive(*args):
    for x in args:
        assert x.l > 0, x


def residual(x, name="balance"):
    # Additional consistency tests, independent of the strict sign tests.
    assert -S//10**11 <= x.l <= 0 <= x.h <= S//10**11, (name, x)


def poly(coeff, x):
    """Horner evaluation for nonnegative coefficients and argument."""
    assert x.l >= 0
    l, h = coeff[-1].l, coeff[-1].h
    for z in coeff[-2::-1]:
        l, h = z.l + l*x.l//S, z.h - ((-h*x.h)//S)
    return I(l, h)


a, b = rat(4, 3), rat(3, 2)
half = rat(1, 2)
root5 = iv(5).sqrt()
t0 = (3-root5)/8


# Spherical volumes and angles
def volume_coefficients(n):
    # Exact factorial moments on the barycentric simplex.
    def square(p):
        return [sum(p[i]*p[j-i] for i in range(j+1)) for j in range(n+1)]

    f = [factorial(i) for i in range(2*n+4)]
    p = square(square([f[2*i]//f[i] for i in range(n+1)]))
    coeff = []
    for j in range(n+1):
        den = f[2*j+3]
        num = sum((-1)**i * comb(j, i) * f[i] * p[i] * (den//f[2*i+3])
                  for i in range(j+1))
        moment = 6 * 2**j * num
        assert 0 < 2**j * moment <= 3**j * den
        coeff.append(rat((j+1)*moment, den))
    return coeff


VCOEFF = volume_coefficients(240)
ACOEF = [rat(comb(2*j, j), (2*j+1)*4**j) for j in range(121)]
assert all(c.l >= 0 for c in VCOEFF + ACOEF)


def arcsin(x):
    assert x.l >= 0 and (x*x).h <= 51*S//100
    # A shorter series suffices for cos(theta), which is at most 1/3.
    h, coeff = (12, ACOEF[:37]) if (x*x).h <= 12*S//100 else (51, ACOEF)
    j = len(coeff)
    assert 10**30 * 100 * h**j < (100-h) * 100**j
    return x*poly(coeff, x*x) + I(0, S//10**30)


pi = 6*arcsin(half)


def sector(t):
    assert 0 < t.l <= t.h <= S//2
    c = 1-2*t
    cos_theta = c/(1+2*c)
    omega = pi/2 - 3*arcsin(cos_theta)
    vi = (t**3*(1-b*t)/18).sqrt()
    # For b*t <= h/100 <= 3/4 the tail is at most (4j+16)(h/100)^j.
    h, coeff = (15, VCOEFF[:49]) if t.h <= S//10 else (75, VCOEFF)
    j = len(coeff)
    assert (b*t).h <= h*S//100
    assert 10**26 * (4*j+16) * h**j < 100**j
    volume = 4*vi*(poly(coeff, t) + I(0, S//10**26))
    positive(volume, omega)
    return volume, omega, vi


def parameter(N):
    def sign_test(t):
        volume, omega, _ = sector(t)
        return 2*pi*omega - N*volume

    assert 8 <= N <= 1000
    if N in (8, 120):
        t = half if N == 8 else t0
        residual(sign_test(t))
        return t
    lo, hi = (t0.h, half.l) if N < 120 else (S//1000, t0.l)
    for _ in range(61):
        mid = (lo+hi)//2
        f = sign_test(I(mid, mid))
        if f.l > 0:
            lo = mid
        else:
            assert f.h < 0
            hi = mid
    assert 0 < (hi-lo)*10**18 < S
    positive(sign_test(I(lo, lo)), -sign_test(I(hi, hi)))
    return I(lo, hi)


def solve(vol, omega, ell, op, coef, H, Hp):
    # Exact solution of the two contact equations, enclosed by intervals.
    positive(ell*omega-vol, op, coef)
    d = (H-omega*Hp/op)/(vol-ell*omega)
    F = (Hp/op-ell*d)/coef
    return d, F


def direct_contacts(t, k, m, d, F):
    """Evaluate the two integrals at b without using the sector identities."""
    assert 0 < t.l <= t.h <= S//2 and k in (0, 1)
    assert -7*S < d.l <= d.h < 7*S and 0 < F.l <= F.h < 7*S
    n = 100
    # At y=1+h use D=C/q, Q=1/q, Z=y^(-3/2).
    term = iv(1)
    start = term
    for j in range(240):
        term = term*2*(j+2)*t/(2*j+5)
        start = start+term
    assert 2**240 > 10**70
    D = [start+I(0, S//10**70)]
    Q, Z = [1/(1-t).sqrt()], [iv(1)]
    for j in range(n+1):
        Q.append(Q[j]*(2*j+1)*t/((2*j+2)*(1-t)))
        Z.append(-Z[j]*(2*j+3)/(2*j+2))
        prev = D[j-1] if j else iv(0)
        D.append(((3 if j == 0 else 0) + 2*t*(j+1)*prev
                  - ((2-4*t)*j+3-4*t)*D[j])/(2*(1-t)*(j+1)))

    def product(x, y, j):
        return sum(x[i]*y[j-i] for i in range(j+1))

    phi = [k*(j+1)*(t/(1-t))**j/(1-t)**2+d*D[j]+F*product(Q, Z, j)
           for j in range(n+2)]
    P = [phi[j]/(j+1) for j in range(n+2)]
    U = [product(Q, P, j) for j in range(n+1)]
    W = [product(Q, P[1:], j) for j in range(n+1)]

    # Moments of h=z-1.  B(b)+b A'(b) integrates W(z)+z U'(z).
    moments = [iv(1)]
    for j in range(1, n+1):
        moments.append(((b-1)**j+2*j*(a-1)*moments[-1])/(2*j+1))
    A = sum(u*h for u, h in zip(U, moments))
    slope = sum(w*h for w, h in zip(W, moments))
    slope += sum(j*U[j]*(moments[j-1]+moments[j]) for j in range(1, n+1))

    # Majorant for both tails from j=n+1, consecutive ratio at most 0.53.
    j = n+1
    assert 100*(j+3)**2*(4+3*j) < 106*(j+2)**2*(1+3*j)
    assert 10**20 * 100 * 64*(j+2)**2*(1+3*j) < 47 * 2**j
    tail = I(-S//10**20, S//10**20)
    qb = (1-b*t).sqrt()
    residual(A+tail-m*qb, "integrated value")
    residual(slope+tail+m*b*t/(2*qb), "integrated derivative")


def constants(t, k, m, N, perturb):
    vol, omega, vi = sector(t)
    c = 1-2*t
    ell = 2*arcsin(t.sqrt())
    op = 6/((1+2*c)**2 * (1-(c/(1+2*c))**2).sqrt())
    vo = vi/((1-t)*(1-a*t)*(1-b*t))
    vip = vi*(b/t-b/(2*(1-b*t)))
    vop = vo*(b/t+1/(1-t)+a/(1-a*t)+b/(2*(1-b*t)))
    coef = a*t*t.sqrt()
    H, Hp = 4*(m*vi-k*vo), 4*(m*vip-k*vop)
    d, F = solve(vol, omega, ell, op, coef, H, Hp)
    if perturb:
        F = F*rat(9999999, 10000000)
    positive(F)
    if N in (8, 120):
        direct_contacts(t, k, m, d, F)
    residual(d*vol+coef*F*omega-H, "contact value")
    residual(d*ell*op+coef*F*op-Hp, "contact derivative")
    target = 2*pi**2*(k*vo+m*vi)/vol
    if N == 24:
        positive(target-rat(787458611, 10**8), rat(787458612, 10**8)-target,
                 256*target-rat(201589, 100))
    if N in (8, 120):
        value = iv(16) if N == 8 else (
            2820*root5-6300 if k else 25*(root5-1)/8)
        residual(target-value)
        residual(4*(k-m)*value+2*pi**2*d+pi*coef*F*N)
        if N == 8:
            residual(d+32*(pi-1)/pi**2)
            residual(F-12*iv(2).sqrt()*(pi-2)/pi)
    return d, F, target


class Jet:
    """Value and first two ordinary derivatives in r."""

    __slots__ = 'f', 'd', 'dd'

    def __init__(self, f, d=0, dd=0):
        self.f, self.d, self.dd = iv(f), iv(d), iv(dd)

    def __add__(x, y):
        if type(y) is not Jet:
            return Jet(x.f+y, x.d, x.dd)
        return Jet(x.f+y.f, x.d+y.d, x.dd+y.dd)

    __radd__ = __add__

    def __neg__(x):
        return Jet(-x.f, -x.d, -x.dd)

    def __sub__(x, y):
        return x+(-y)

    def __rsub__(x, y):
        return (-x)+y

    def __mul__(x, y):
        if type(y) is not Jet:
            return Jet(x.f*y, x.d*y, x.dd*y)
        return Jet(x.f*y.f, x.d*y.f+x.f*y.d,
                   x.dd*y.f+2*x.d*y.d+x.f*y.dd)

    __rmul__ = __mul__

    def inv(x):
        z = 1/x.f
        return Jet(z, -x.d*z*z, (2*x.d*x.d*z-x.dd)*z*z)

    def __truediv__(x, y):
        if type(y) is not Jet:
            return x*(1/iv(y))
        return x*y.inv()

    def __rtruediv__(x, y):
        return x.inv()*y

    def sqrt(x):
        z = x.f.sqrt()
        dz = x.d/(2*z)
        return Jet(z, dz, (x.dd-2*dz*dz)/(2*z))


def fields(t, k, d, F):
    q1 = (1-t).sqrt()
    M = 240
    j = M+1
    assert 76*(j+1)**3 < 78*j**3
    assert 10**18 * 100 * 4*j**3 * 76**j < 22 * 100**j
    assert 10**16 * 100 * 76**j < 24 * 100**j

    # The coefficients c_j t^j of C/q, and the polynomials K, L.
    c = [iv(1)]
    for j in range(M):
        c.append(c[-1]*2*(j+2)*t/(2*j+5))
    K, L = [iv(0)]*(M+1), [iv(0)]*(M+1)
    K[M] = c[M]/(M+1)
    for i in range(M-1, -1, -1):
        K[i] = K[i+1]+c[i]/(i+1)
        L[i] = L[i+1]+K[i+1]

    def coefficients(p):
        return (p, [p[i]*(2*i) for i in range(1, len(p))],
                [p[i]*(2*i)*(2*i-1) for i in range(1, len(p))])

    K, L = coefficients(K), coefficients(L)
    assert all(z.l >= 0 for row in (c, *K, *L) for z in row)

    def uw(r):
        y = r*r
        assert r.l >= 0 and (t*y).h <= 76*S//100
        tail = I(0, S//10**18)

        def series(p):
            return Jet(poly(p[0], y)+tail, poly(p[1], y)*r+tail,
                       poly(p[2], y)+tail)

        x = Jet(r, 1)
        q = (1-x*x*t).sqrt()
        T = 1/(q+x*q1)
        u = (x*(series(K)*d+k/(q*q)/(1-t))+T*(2*F))/q
        w = (x*(series(L)*d+(k/(q*q))*t/(1-t)**2)
             - T*((1-(1+x*x)*t)/(x*q+q1)+q1)*(F/q1))/q
        return u, w

    def knots(y):
        r = y.sqrt()
        u, w = uw(r)
        return u.f/r, w.f/r, (r*u.d-u.f)/(2*r**3)

    def phi(y):
        z = t*y
        assert y.l > 0 and z.h <= 76*S//100
        D = poly(c, y)+I(0, S//10**16)
        return k/(1-z)**2+d*D+F/(y*y.sqrt()*(1-z).sqrt())

    return uw, knots, phi


def derivatives(uw, R):
    def visit(r, depth):
        assert depth <= 24, r
        u, w = uw(r)
        us = r*r*u.dd-3*r*u.d+3*u.f
        ws = r*w.d-w.f
        if us.l > 0 and ws.l > 0:
            return 1
        mid = (r.l+r.h)//2
        return visit(I(r.l, mid), depth+1) + visit(I(mid, r.h), depth+1)

    return visit(I(0, R.sqrt().h), 0)


def polar(t, d, knots, phi, Ap, Bb, Bp, Ba, Upa):
    p, Wb, _ = knots(b)
    v = -Wb
    qb = (1-b*t).sqrt()
    positive(-Bb, Ap, p, v, Ba+3*v, Ba+3*v+2*(b-a)*Upa/3)
    gamma = Bp/Ap-1
    residual(Bp-(gamma+1)*Ap)
    f = phi(b)
    positive(gamma, 1/qb**4+d-qb**2*f, f-p-v,
             f-v*(rat(3, 8)+gamma/24+rat(1, 48)/qb**2))


def inscribed(t, d, F, knots, phi, R, Ba, Ua, Upa):
    Ur, Wr, _ = knots(R)
    wmid = knots(rat(9, 4))[1]
    positive(-Wr, -Upa, Ba-3*wmid+2*(R-a)*Upa/3,
             Ba-(1+3*rat(9, 4)/2)*Wr+2*(R-a)*Upa/3)
    # Monotone endpoint sums for B(R), with exact polynomial weights.
    n = 8
    lo = hi = iv(0)
    for j in range(n):
        l, h = rat(j, n), rat(j+1, n)
        factor = 1-(h*h+h*l+l*l)/3

        def integrand(x):
            _, W, Up = knots(a+(R-a)*x*x)
            return W+a*factor*Up

        lo = lo+integrand(l)/n
        hi = hi+integrand(h)/n
    Br = I(lo.l, hi.h)
    qr = (1-R*t).sqrt()
    positive(Wr-Br, Ur-Wr-(2*Ua+Ur)/3+Br, Ur+(1/t-1)*Wr,
             Br/b+t/(2*qr), phi(R)-qr*(Ur-Wr), d,
             d*t*rat(4, 5)-3*F/(2*R**2*R.sqrt()*qr))
    return Br


# Typeset enclosures. Use strict endpoint comparisons, with one unit in
# the last place between the two endpoints in every table entry.
TABLE = {
    ('polar', 8): ('-6.94364', '-6.94363', '6.16676', '6.16677'),
    ('polar', 24): ('-2.16586', '-2.16585', '0.81914', '0.81915'),
    ('polar', 120): ('-1.27509', '-1.27508', '0.15656', '0.15657'),
    ('hull', 120): ('0.64934', '0.64935', '0.17752', '0.17753')
}


def decimal(s):
    whole, frac = s.split('.')
    return rat(int(whole+frac), 10**len(frac))


def table_row(name, N, d, F):
    key = (name, N)
    if key in TABLE:
        dl, dh, fl, fh = TABLE[key]
        for x, lo, hi in ((d, dl, dh), (F, fl, fh)):
            l, h = decimal(lo), decimal(hi)
            assert h.h-l.l == S//10**5
            positive(x-l, h-x)


def printed_values():
    # Require the displayed values in the accompanying source, ignoring spacing.
    source = Path(__file__).resolve().parents[1] / 'main.tex'
    text = ''.join(source.read_text(encoding='ascii').split())

    def published(fragment):
        assert ''.join(fragment.split()) in text, fragment

    assert set(TABLE) == {('polar', 8), ('polar', 24),
                          ('polar', 120), ('hull', 120)}
    for (name, N), (dl, dh, fl, fh) in TABLE.items():
        row = r'\text{' + name + '}&' + str(N)
        published(row+f'&({dl},{dh})&({fl},{fh})')
    published(r'S(K)^4/V(K)^3\ge4096,')
    published(r'S(K)^4/V(K)^3\ge256(2820\sqrt5-6300).')
    published(r'\frac{25}{8}(\sqrt5-1).')
    published(r'L_8=16,\qquad L_{120}=2820\sqrt5-6300,\qquad'
              r'I_{120}=25(\sqrt5-1)/8.')
    published(r'd=-\frac{32(\pi-1)}{\pi^2},\qquad'
              r'F=\frac{12\sqrt2(\pi-2)}{\pi},\qquad \lambda=2(\pi-2).')
    published(r'7.87458611<L_{24}<7.87458612')
    published(r'2.79938<I_{37}<2.79939')
    published(r'3.08820<I_{48}<3.08821')
    published(r'S^4/V^3>2015.89')
    published(r'-0.04608<B(3)<-0.02924')
    published(r'$993$ polar cases and $84$ inscribed cases use')
    published(r'$5247$ final subintervals')
    published(r'$4420$ and $827$ respectively.')
    # Ranges of Theorem 3 and their other statements.
    published(r'for $8$ to $1000$ facets and upper bounds for inscribed volume for $37$ to $120$ vertices.')
    published(r'extends the facet bound through $1000$ facets and the vertex bound down to $37$ vertices.')
    published(r'If $8\le N\le1000$ and the convex four-polytope $K$')
    published(r'If $37\le N\le120$, the convex hull of at most $N$')
    published(r'&&(N=8,\ldots,1000),')
    published(r'&&(N=37,\ldots,120).')
    published(r'&&(8\le N<1000),')
    published(r'&&(37\le N<120).')
    published(r'For each other integer $N$ from $9$ to $1000$')
    published(r'For $120<N\le1000$ bisect between $10^{-3}$')
    published(r'uses the cutoff $R=3$ throughout $37\le N\le120$.')


def certify(N, k, perturb=False):
    assert (k == 1 and 8 <= N <= 1000) or (k == 0 and 37 <= N <= 120)
    m = 1-k
    R = b if k else iv(3)
    t = parameter(N)
    d, F, target = constants(t, k, m, N, perturb)
    name = 'polar' if k else 'hull'
    table_row(name, N, d, F)
    uw, knots, phi = fields(t, k, d, F)
    leaves = derivatives(uw, R)
    Ua, Wa, Upa = knots(a)
    Ba = Wa+2*a*Upa/3
    positive(phi(iv(1)), -Wa/2-Upa/3)
    if k:
        p, Wb, _ = knots(b)
        Ap = p/(2*(b-a))
        Bb = -b*Ap
        Bp = (Wb+2*a*Ap-Bb)/(2*(b-a))
        polar(t, d, knots, phi, Ap, Bb, Bp, Ba, Upa)
    else:
        Br = inscribed(t, d, F, knots, phi, R, Ba, Ua, Upa)
        positive(target-pi**2/4)
        if N == 37:
            positive(target-rat(279938, 10**5), rat(279939, 10**5)-target)
        if N == 48:
            positive(target-rat(308820, 10**5), rat(308821, 10**5)-target)
        if N == 120:
            positive(Br+rat(4608, 10**5), -rat(2924, 10**5)-Br)
            print('B(3)', Br)
    print(name, N, 't', t, 'V', target, 'd', d, 'F', F, 'leaves', leaves)
    return target, pi*t*t.sqrt()*F/3, leaves


def main():
    if argv[1:] == ['--wrong-constant']:
        certify(120, 1, perturb=True)
        return
    if argv[1:]:
        raise SystemExit("Run python3 -I -B anc/certificate.py [--wrong-constant]")
    printed_values()
    total = 0
    for N in range(8, 1001):
        value, penalty, leaves = certify(N, 1)
        total += leaves
        if N > 8:
            # Adjacent secant slopes are strictly between the two tangents.
            gap = previous-value
            positive(gap-penalty, previous_penalty-gap)
        previous, previous_penalty = value, penalty
    print('Polar leaves', total)
    hull_total = 0
    for N in range(37, 121):
        value, penalty, leaves = certify(N, 0)
        hull_total += leaves
        if N > 37:
            gap = value-previous
            positive(gap-penalty, previous_penalty-gap)
        previous, previous_penalty = value, penalty
    print('Hull leaves', hull_total)
    assert (total, hull_total) == (4420, 827) and total+hull_total == 5247
    print('OK, 993 polar cases and 84 hull cases,', total+hull_total, 'leaves')


if __name__ == '__main__':
    main()
