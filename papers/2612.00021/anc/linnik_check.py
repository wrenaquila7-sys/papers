"""Ramanujan sums, orbit masses and rational budgets for four dyadic summands."""
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, isqrt, lcm, prod

A, B, D, T = 2063, 269, 616, 7300  # numerators, common denominator 10000
SECOND = F('1.27926')
FOURTH = F('1.05549')
ENERGY = (F('6.7814')-2)*SECOND/2 + F('.69315')/4


def prime_factors(q):
    """Distinct prime factors of an odd squarefree integer; None for a square factor."""
    assert q>0 and q%2
    remaining = q
    primes = []
    for p in range(3, isqrt(q)+1, 2):
        if remaining%p:
            continue
        remaining //= p
        if remaining%p==0:
            return None
        primes.append(p)
    if remaining>1:
        primes.append(remaining)
    return primes


def ramanujan(primes, n):
    return prod(p-1 if n%p==0 else -1 for p in primes)


def convolve(left, right):
    """Circular convolution with exact radix packing, including signed inputs."""
    q = len(left)
    assert len(right)==q
    dl, dr = max(0,-min(left)), max(0,-min(right))
    ml, mr = max(left)+dl, max(right)+dr
    # Each raw product coefficient is strictly smaller than 256**width.
    largest = max(ml,mr,q*ml*mr)
    width = max(1, (largest.bit_length()+7)//8)
    def pack(values, shift):
        return int.from_bytes(b''.join((x+shift).to_bytes(width,'little') for x in values),'little')
    words = (pack(left,dl)*pack(right,dr)).to_bytes(2*q*width,'little')
    coeffs = [int.from_bytes(words[i:i+width],'little') for i in range(0,len(words),width)]
    correction = dl*sum(right) + dr*sum(left) + q*dl*dr
    return [coeffs[i]+coeffs[i+q]-correction for i in range(q)]


def ramanujan_transform(values, primes):
    """For each N compute sum_r values[r] c_q(r-N) using divisor classes."""
    q = len(values)
    assert prod(primes)==q
    divisors = [(1,1)]
    for p in primes:
        divisors = [(d,-sign) for d,sign in divisors] + [(d*p,sign) for d,sign in divisors]
    result = [0]*q
    for d, sign in divisors:
        classes = [0]*d
        for r,v in enumerate(values):
            classes[r%d] += v
        for r in range(q):
            result[r] += sign*d*classes[r%d]
    return result


def orbit(q):
    """One period common to 2^nu modulo q and (-1)^nu, starting at nu=0."""
    values = []
    r = 1%q
    while True:
        values.append(r)
        r = 2*r%q
        if r==1%q and len(values)%2==0:
            return values


def local_data(q, primes):
    """Signed numerators at each target, denominator, and two positive traces."""
    phi = prod(p-1 for p in primes)
    residues = orbit(q)
    m = len(residues)
    u = [0]*q
    v = [0]*q
    w = [0]*q
    for j,r in enumerate(residues):
        u[r] += 1
        v[r] += (-1)**j
        w[3*r%q] += 1
    pairs = convolve(u,u)
    terms = zip(convolve(pairs,pairs), convolve(pairs,convolve(v,v)),
                convolve(pairs,u), pairs, convolve(pairs,w))
    signed = [10000*four+T*alt-A*m*three-B*m*m*two-D*m*adj
              for four,alt,three,two,adj in terms]
    def trace(values, power):
        auto = convolve(values,values[:1]+values[:0:-1])
        return F(ramanujan_transform(auto,primes)[0],m**power*phi**2)
    return ramanujan_transform(signed,primes),10000*m**4*phi**2,trace(u,2),trace(pairs,4)


def direct_checks():
    for q in range(1,31):
        u = [(-1)**i*(i%5) for i in range(q)]
        v = [(7*i)%11-4 for i in range(q)]
        expected = [sum(u[j]*v[(r-j)%q] for j in range(q)) for r in range(q)]
        assert convolve(u,v)==expected
    for q in (1,3,5,7,15,21,31):
        primes = prime_factors(q)
        coeffs,den,trace2,trace4 = local_data(q,primes)
        phi = sum(gcd(j,q)==1 for j in range(q))
        seq = orbit(q)
        m = len(seq)
        rs = [ramanujan(primes, j) for j in range(q)]
        assert trace2==F(sum(rs[(i-j)%q] for i,j in product(seq,repeat=2)),m**2*phi**2)
        assert trace4==F(sum(rs[(i+j-k-h)%q] for i,j,k,h in product(seq,repeat=4)),m**4*phi**2)
        for n in range(q):
            two = sum(rs[(i+j-n)%q] for i,j in product(seq,repeat=2))
            three = sum(rs[(i+j+k-n)%q] for i,j,k in product(seq,repeat=3))
            adj = sum(rs[(i+j+3*k-n)%q] for i,j,k in product(seq,repeat=3))
            four = sum((10000+T*(-1)**(k+h))*rs[(i+j+seq[k]+seq[h]-n)%q]
                       for i,j,k,h in product(seq,seq,range(m),range(m)))
            assert F(four-A*m*three-B*m*m*two-D*m*adj,10000*m**4*phi**2)==F(coeffs[n],den)


def sqrt_up(x, scale=10**15):
    r = isqrt(x.numerator*scale**2//x.denominator)
    if r*r*x.denominator < x.numerator*scale**2:
        r += 1
    return F(r,scale)


def rounded(x, direction, digits=12):
    scale = 10**digits
    u = ceil(x*scale) if direction=='up' else (x*scale).__floor__()
    return f'{u//scale}.{u%scale:0{digits}d}'


def budgets():
    assert ENERGY==F('3.231614382')
    a,b = F('0.244'),F('0.022')
    u,v = SECOND-1-F(1,8),F('.0555')-F(1,32)
    assert F('.0612')**2 > u*v
    local3 = F(1,32)+a/16-b/8
    assert local3==F(7,160)
    loss6 = v+F('.0612')*a+b*u
    major6 = 1-a-b+local3-loss6
    margin6 = major6-F('.227')*ENERGY
    assert loss6==F('.04257652') and margin6==F(798507643,500000000000)
    assert margin6>=F('.0015970152') and 2*margin6>F('.0031')

    retained = second = fourth = F(0)
    groups = 0
    for ell in range(1,802,2):
        primes = prime_factors(ell)
        if ell%3==0 or primes is None:
            continue
        left,p,s2,s4 = local_data(ell,primes)
        right,q,r2,r4 = local_data(3*ell,primes+[3])
        denom = lcm(p,q)
        # A complete paired denominator group is minimised over one target.
        least = min(left[n%ell]*(denom//p) + right[n]*(denom//q)
                    for n in range(3*ell) if n%3)
        retained += F(least,denom)
        second += s2+r2
        fourth += s4+r4
        groups += 1
    assert groups==245
    t2,t4 = SECOND-second,FOURTH-fourth
    assert 0<=t2<=F('.006404749431') and 0<=t4<=F('.001101524575') < F('.001111524575')
    a,b,d,t = [F(k,10000) for k in (A,B,D,T)]
    loss = (1+t*sqrt_up(F(40,9)))*t4+a*sqrt_up(t2*t4)+b*t2+d*sqrt_up(F(3,2)*t2*t4)
    assert retained >= F('.712733093751') and loss <= F('.003717378704') < F('.003746157651')
    major = F('.712733093751')-F('.003746157651')
    assert major==F('.708986936100') and retained-loss>=major
    signed = major-F('.2192')*ENERGY
    lower = signed/(1+t)
    assert signed==F(771329457,1250000000000) and lower==F(771329457,2162500000000)
    assert lower>=F('.0003566841') and 2*lower>F('.000713')
    print('Energy upper',rounded(ENERGY,'up'))
    print('Multiples of six: major lower',rounded(major6,'down'),'margin',rounded(margin6,'down'))
    print('Retained groups',groups,'signed lower',rounded(retained,'down'))
    print('Retained traces, lower',rounded(second,'down'),rounded(fourth,'down'))
    print('Tail traces, upper',rounded(t2,'up'),rounded(t4,'up'),'tail cost upper',rounded(loss,'up'))
    print('Other even targets: major lower',rounded(major,'down'),'signed lower',rounded(signed,'down'))
    print('Pure-count bounds (multiples of six / all even): 0.0015970152 / 0.0003566841')
