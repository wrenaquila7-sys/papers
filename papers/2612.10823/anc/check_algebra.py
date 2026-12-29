"""Finite algebra checks for Sections 4 to 6 of "Entropic transport and the
Blaschke-Santalo inequality in Funk geometry" (W. Aquila, December 2026).
Python 3, standard library only, exact rational arithmetic.

The inequalities of the paper are proved analytically. This script only tests finite
identities that the proofs use: the second-order algebra of the splitting argument and
the equality analysis of Section 5, the Gaussian means of Section 6, the coefficient
form of the two radial identities of Section 4 with the value for the Euclidean ball,
and the product step of the remark on sums of squared gauges.
"""
from fractions import Fraction as Q
from math import factorial
from random import Random
rng=Random(51)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def mv(A,x):
    return [dot(row,x) for row in A]

def mm(A,B):
    return [mv(list(zip(*B)),row) for row in A]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

# Explicit finite distributions. Check how centering changes under splitting.
for n in range(1,13):
    z=[[rng.randrange(-20,21) for _ in range(2*n)] for _ in range(11)]
    w=[rng.randrange(1,15) for _ in z]
    p=[Q(x,sum(w)) for x in w]
    l=[rng.randrange(-5,6) for _ in z]
    l=[x-dot(p,l) for x in l]
    assert not dot(p,l)
    def info(p):
        assert sum(p)==1 and min(p)>0
        m=mv(list(zip(*z)),p)
        raw=dot(p,[dot(v[:n],v[n:]) for v in z])
        product=dot(m[:n],m[n:])
        return [raw-product, dot(p,[dot(v,v) for v in z])-dot(m,m),product]
    t=Q(1,12)
    a=mv(list(zip(*z)),[x*y for x,y in zip(p,l)])
    atb=dot(a[:n],a[n:])
    plus,minus=[info([x*(1+s*t*y) for x,y in zip(p,l)]) for s in [-1,1]]
    assert [((x+y)/2-v)/t**2 for x,y,v in zip(plus,minus,info(p))]==[-atb,-dot(a,a),atb]
    # The t^2 coefficient in (1+t*l) log(1+t*l) is (-1/2+1)*l^2.
    e2=dot(p,[x*x for x in l])
    for c,F in [(0,Q(5)),(3,Q(5)),(7,Q(25)),(18,Q(19))]:
        N2=F*F-c*c
        L,U=(F+c)/n,(F-c)/n
        assert L-U==Q(2*c,n) and L*U==N2/n**2
        gain=atb-c*atb/F-e2*N2/(2*n*F)
        assert gain==(F-c)/(2*F)*(2*atb-L*e2)
print('PASS  Split means, covariance, trace penalty, supporting-plane coefficient.')

# Equality algebra after whitening the first marginal. Nonzero skew blocks allowed here.
for n in range(1,8):
    a,b=Q(2,5),Q(7,5)
    I=eye(n)
    W=[[rng.randrange(-3,4) for j in range(n)] for i in range(n)]
    D=[[W[i][j]-W[j][i] for j in range(n)] for i in range(n)]
    D2=mm(D,D)
    B=[[b*b*I[i][j]-D2[i][j] for j in range(n)] for i in range(n)]
    C=[[a*I[i][j]+D[i][j] for j in range(n)] for i in range(n)]
    S=[x+y for x,y in zip(I,C)]+[list(x)+y for x,y in zip(zip(*C),B)]
    J=eye(2*n)[n:]+eye(2*n)[:n]
    assert mm(mm(S,J),S)==[[2*a*x+(b*b-a*a)*y for x,y in zip(v,w)] for v,w in zip(S,J)]
    assert sum(B[i][i] for i in range(n))==n*b*b+sum(dot(x,x) for x in D)
print('PASS  Gaussian block equation and sign of the skew-block correction.')

# Scalar optimization and means. Work with N/n and covariance per coordinate
# at a rational point of the unit circle. No logarithm needs approximation.
for t in [Q(j,20) for j in range(20)]:
    r,s=2*t/(1+t*t),(1-t*t)/(1+t*t)
    a,b=r/s**2,1/s**2
    assert b*b-a*a==1/s**2
    assert b-r*a==s*(1/s)==1 and a==r*b
    for H in [Q(1,3),Q(1),Q(15)]:
        lin=Q(3,2)
        x,y=-lin/H/(1+r),lin/(1+r)
        assert H*x-r*y==-lin and y/H-r*x==lin/H
        assert (1-r)*x*y==-(1-r)*lin**2/H/(1+r)**2
print('PASS  Scalar equality, normalization, shifted Gaussian means.')

# Represent each constant as coefficient times pi^exponent.
# A[m] = 2/pi integral_0^(pi/2) cos(theta)^m dtheta.
# B[m] = 2^m Gamma(1+m/2)^2. V[n] = omega_n^2.
A=[(Q(1),0),(Q(2),-1)]
B=[(Q(1),0),(Q(1,2),1)]
V=[(Q(1),0),(Q(4),0)]
for m in range(130):
    A.append((A[m][0]*Q(m+1,m+2),A[m][1]))
    B.append((B[m][0]*(m+2)**2,B[m][1]))
    V.append((V[m][0]*Q(4,(m+2)**2),V[m][1]+2))
for m in range(len(A)):
    assert A[m][0]*B[m][0]==factorial(m) and A[m][1]+B[m][1]==0
# Independently compare angular average of G with radial integral for Euclidean ball.
# Use the Taylor series in r^2 after division by r^n.
for n in range(1,41):
    angular=radial=Q(1)
    for k in range(41):
        m=n+2*k
        assert (A[m][0]*2**n*angular/factorial(n), A[m][1]+n)==(V[n][0]*n*radial/m,V[n][1])
        angular*=Q(n+2*k,2*k+2)
        radial*=Q(n+1+2*k,2*k+2)
print('PASS  All angular constants through m=131 and ball terms n=1..40, k=0..40.')

# The product of the two different radial factors for the FIRST moment.
# Squaring keeps all coefficients rational times an integer power of pi.
for m in range(131):
    assert B[m][0]*B[m+1][0]==Q(factorial(m+1)**2,2)
    assert B[m][1]+B[m+1][1]==1
for n in range(1,38):
    for j in range(65):
        m=n+j
        # Compare the exponential series with (1-r*x.y)^(-n-2).
        k=Q(factorial(n+1+j),factorial(j)*factorial(n+1))
        assert B[m][0]*B[m+1][0]/factorial(j)**2==Q(1,2)*(factorial(n+1)*k)**2
print('PASS  First-moment coefficients including the sqrt(pi/2) factor.')

# Product step. Convolve the Gaussian series k times, then angular-average
# termwise and compare with the dimension nk Euclidean integral.
for n in range(1,8):
    coeff=[Q(1)]
    for j in range(1,14):coeff.append(coeff[-1]*Q(n+2*j-2,2*j))
    c=[Q(1)]+[Q(0)]*13
    for k in range(1,7):
        c=[sum(c[i]*coeff[j-i] for i in range(j+1)) for j in range(14)]
        d=n*k
        radial=Q(1)
        for j in range(14):
            m=d+2*j
            assert (2**d*c[j]*A[m][0],d+A[m][1])==(factorial(d)*d*V[d][0]*radial/m,V[d][1])
            radial*=Q(d+1+2*j,2*j+2)
print('PASS  Products of 1..6 copies and angular averaging in the lifted dimension.')
