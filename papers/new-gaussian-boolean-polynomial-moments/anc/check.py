"""Finite inequalities in Sharp Gaussian and Boolean polynomial moments.

Run with Python 3 and python-flint. See README.md.
All inputs are integers or fractions. All analytic enclosures use Arb balls.
No external data files, numerical optimizers or random choices are used.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

from flint import arb as B, ctx

ctx.prec = 88
ctx.threads = 1
C = Q(1, 1000)


def ball(q):
    return B(q.numerator) / q.denominator


@lru_cache(None)
def rho(q):
    p = ball(q)
    return (B.pi().sqrt() * (1 + p/2).gamma() / ((p+1)/2).gamma()) ** (2/p) / 2


@lru_cache(None)
def limit(d):
    # Lower bound for either squared norm divided by (p-1)^d.
    return (d / B(1).exp()) ** d / factorial(d)


def require(test, *details):
    if not test:
        raise ArithmeticError(*details)


def profiles(q, N, m, both=True):
    """Bounds on squared norms divided by (q-1)^j, for 1 <= j <= N.

    Grid size 1/m. The four lists are lower and upper for the Hermite,
    then lower and upper in the prescribed parity space. At degree
    zero the bounds are exactly one.
    """
    p = ball(q)
    z = 1 / (p-1)
    J = 1 + isqrt(int(4*m*m * (Q(3, 5)*q*N + 25)))
    require(Q(J*J, 4*m*m) > Q(3, 5)*q*N+25)
    mass = (2 / B.pi()).sqrt() / m
    tail = B(-25).exp()
    step = 2*m
    # h_j(x) / (p-1)^(j/2) is the integer recurrence times scale[j].
    scale = [(z**j / factorial(j)).sqrt() / step**j for j in range(N+1)]
    # The calculations below use the *unscaled* Hermites for mixtures.
    norm = [1/(B(factorial(j)).sqrt() * step**j) for j in range(N+1)]
    alpha, beta = B(17)/20, B(1)/2
    hi_beta = B(17)/20
    H = [B(0) for _ in range(N+1)]
    F = [B(0) for _ in range(N+1)]
    K = [B(0) for _ in range(N+1)]
    for i in range(J):
        b = 2*i+1
        w = mass * (-B(b*b)/(2*step*step)).exp()
        # D_j = step^j He_j(b/step), entirely integer.
        h0, h1 = 1, b
        if both:
            h, s, k = [B(1)], [B(1)], [B(1)]
        for j in range(1,N+1):
            H[j] += w * (scale[j] * abs(h1))**p
            if both:
                a = norm[j] * h1
                h.append(a)
                s.append(a + z*s[j-2] if j >= 2 else a)
                k.append(a*a + k[j-2] if j >= 2 else a*a)
                A, D = (alpha, beta) if j < 14 else (1, hi_beta)
                g = a
                if j >= 2:
                    g = g + A*z*h[j-2]
                if j >= 4:
                    g = g + D*z*z*s[j-4]
                # Monotone endpoints avoid powering balls straddling zero.
                F[j] += w * g.abs_lower()**p
                K[j] += w * k[j].abs_upper()**(p/2)
            h0, h1 = h1, b*h1-j*step*step*h0
    ans = [[B(1)] + [None]*N for _ in range(4)]
    for j in range(1,N+1):
        e = (j*p+1)/(8*m*m)
        require(e < 1)
        ans[0][j] = (H[j]/(1+e))**(2/p)
        ans[1][j] = ((H[j]+tail)/(1-e))**(2/p)
        if both:
            A, D = (alpha, beta) if j < 14 else (1, hi_beta)
            L = 1 + sum(((A if l == 1 else D)*z**l)**2 for l in range(1,j//2+1))
            ans[2][j] = (F[j]/(1+e))**(2/p) * z**j / L
            ans[3][j] = ((K[j]*z**(j*p/2)+tail)/(1-e))**(2/p)
        for row in range(0,4 if both else 2,2):
            require(0 < ans[row][j] and ans[row+1][j].is_finite(), 'enclosure', q,j)
    return ans


def angular():
    for q,h in [('6',737),('4',817),('7/2',848),('29/9',868),('3',886)]:
        require(rho(Q(q)) < B(h)/1000, 'angle', q)
    require(rho(Q(6)) > B(736)/1000)
    print('five angular bounds OK')


def high():
    grid = [Q(s) for s in ('3','49/16','25/8','13/4','27/8','7/2',
                           '15/4','4','9/2','5','8')]
    N = 217
    previous = None
    for b in grid+[None]:
        current = profiles(b,N,64) if b else None
        if previous:
            maximum = B(0)
            for d in range(14,N+1):
                L = current[2][d] if b else limit(d)
                require(previous[3][d-2] < ball(Q(99,100)*(a-1))*L, 'two-step',a,b,d)
                for k in (0,2):
                    L = current[k][d] if b else limit(d)
                    ratio = rho(a)*previous[k+1][d-1]/L
                    require(ratio < ball(1-C), 'high',a,b,d,k,ratio)
                    maximum = maximum.max(ratio)
            require(maximum < B(993)/1000, 'large-order table', a,b)
            print('orders 14-217', a, b or 'inf', 'upper', maximum.upper().str(7), flush=True)
        a, previous = b, current


@lru_cache(None)
def low_data(q):
    return profiles(q,13,64)


def covers(a,b,d,k):
    # r=p. Monotonicity of the normalized sharp constants and rho.
    W = low_data(a)
    L = low_data(b)[k][d] if b else limit(d)
    if k == 2:
        if not (W[3][d-2] < ball(Q(99,100)*(a-1))*L):
            return False
    if rho(a)*W[k+1][d-1] < ball(1-C)*L:
        return True
    if b is None:
        return False
    # Fixed r >= b. Use log convexity of the p-th moment at 2 and p.
    for i in range(49,161):
        r = Q(i,16)
        if r < b or r*(4-a)>4:
            continue
        beta = a*(r-2)/(r*(a-2))
        base = ball((1-C)*(a-1)**d) * W[k][d]
        lhs = ball((b-1)*(r-1)**(d-1)) * rho(r) * low_data(r)[k+1][d-1]
        if lhs < base**ball(beta):
            return True
    return False


def split(a,b,d,k,depth=0):
    if covers(a,b,d,k):
        return 1
    require(b is not None and depth<14, 'uncovered',a,b,d,k)
    m=(a+b)/2
    return split(a,m,d,k,depth+1)+split(m,b,d,k,depth+1)


def low():
    grid = list(map(Q,(3,4,5,6,8,12,16)))+[None]
    for d in range(2,14):
        counts = [sum(split(a,b,d,k) for a,b in zip(grid,grid[1:])) for k in (0,2)]
        print('order',d,'certified intervals',*counts,flush=True)
    print('sets of small order bounds',low_data.cache_info().currsize)


def samples():
    # For each specified q below 3, propagate an upper bound on the
    # unpenalized optimum, normalized by (q-1)^d. The penalty is needed
    # only at the target order.
    for text,d0,N,m,cap in [
        ('11/4',13,140,64,9640), ('5/2',20,165,64,9820), ('23/10',35,235,64,9890),
        ('11/5',54,332,96,9920), ('21/10',112,660,160,9987), ('41/20',228,1380,320,9996)
    ]:
        q = Q(text)
        p = ball(q)
        c = ball(C*(q-2))
        lo, hi, _, _ = profiles(q,N,m,False)
        gain = rho(q)
        previous = hi[1]
        maximum = B(0)
        for d in range(2,N+1):
            cost = gain*previous
            if d>=d0:
                ratio = cost/lo[d]
                require(ratio < 1-c, 'sample',text,d,ratio)
                maximum = maximum.max(ratio)
            previous = cost.max(hi[d])
        require(maximum < B(cap)/10000, 'sample table',text)
        y = 1/(p-1)
        S = y*y - 2*y*y.log()
        require((1-c)*(S-(B(N).log()+3)/(N+1)) > gain, 'remaining orders',text)
        print('exponent',q,'orders from',d0,'through',N,
              'upper',maximum.upper().str(7),'and tail OK',flush=True)


if __name__ == '__main__':
    angular()
    low()
    high()
    samples()
    print('all checks passed')
