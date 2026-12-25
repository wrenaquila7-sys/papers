"""Exact checks for Sections 8 and 9 of "Entropic transport and the Blaschke-Santalo
inequality in Funk geometry" (W. Aquila, December 2026). Python 3, standard library only.

The script recomputes, in exact rational arithmetic and without orthogonal polynomials,
the second derivatives of the ratio F_r along the cubic direction of Section 8 and along
the planar polynomial of degree nine of Section 9, together with the polynomial
identities for D_m and b_m. It checks algebra and signs. The differentiation under the
integral sign is justified in the paper (the lemma of Section 7).
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from collections import defaultdict

def D(m,r):
    return ((2*m+1)*(1-r*r)-2*(1-r**(2*m+1)))/(1-r)**2

def b(m,d):
    a=F(1)
    for j in range(1,m+1):a*=F(2*j+d,2*j)
    return a

def S(d,r,M):
    return sum(b(m,d)*r**(4*m)/D(m,r) for m in range(1,M+1))

# Verify D identity coefficient by coefficient, including the two end terms.
for m in range(1,121):
    A=[2*m-1]+[2*(2*m-j) for j in range(1,2*m)]
    poly=[0]*(2*m+2)
    for j,z in enumerate(A):
        for k,c in enumerate((1,-2,1)):poly[j+k]+=z*c
    target=[0]*(2*m+2)
    target[0],target[2],target[-1]=2*m-1,-(2*m+1),2
    assert target==poly
    assert sum(A)==4*m*m-1
    assert b(m,1)==F((2*m+1)*comb(2*m,m),4**m)
    assert b(m,2)==m+1
print('D polynomial, endpoint and b(m,1), b(m,2) identities checked for m=1,...,120.')

# Planar case with a simple suboptimal choice of rational coefficients.
r=F(199,200)
u=1-r*r
M=4
a=sum(F(m+1,4*m*m-1)*r**(2*m) for m in range(1,M+1))
cost=sum(F(m+1,4*m*m-1) for m in range(1,M+1))
assert a>F(26,25) and cost==F(334,315)<F(26,25)**2
print('r, u, A, worst-case cost:',r,u,a,cost)
print('A^2 - worst-case cost =',a*a-cost)
assert S(2,r,4)>1
# Represent x_1 (A - sum L_m^1((x_1^2+x_2^2)/2)/(4m^2-1)) by its monomial coefficients.
h=defaultdict(F)
h[1,0]=a
for m in range(1,M+1):
    for i in range(m+1):
        for j in range(i+1):
            h[1+2*j,2*(i-j)]-=F((-1)**i*comb(m+1,i+1)*comb(i,j),2**i*factorial(i)*(4*m*m-1))
assert len(h)==15
def derivative(p,coord):
    out={}
    for index,w in p.items():
        if index[coord]:
            key=list(index)
            key[coord]-=1
            out[tuple(key)]=index[coord]*w
    return out
# Independent Wick computation. No orthogonal polynomials, spectral formulas
# or differentiation under an integral sign used in the moment evaluation.
@lru_cache(None)
def pair(i,j,c):
    if i<0 or j<0:return F(0)
    if not i+j:return F(1)
    if not i:return pair(j,0,c)
    return (i-1)*pair(i-2,j,c)+c*j*pair(i-1,j-1,c)
def expectation(p,q,c):
    return sum(a*b*pair(i,k,c)*pair(j,l,c) for (i,j),a in p.items() for (k,l),b in q.items())
for axis in [(1,0),(0,1)]:
    assert sum(a*pair(i+axis[0],j+axis[1],F(0))*u**((i+j+1)//2) for (i,j),a in h.items())==0
e2=expectation(h,h,F(1))
ec=expectation(h,h,r)
grad=sum(expectation(p,p,F(1)) for p in (derivative(h,0),derivative(h,1)))
normalized_second=(2*(e2-ec)-u*grad)/u**2
spectral=(a*a-sum((m+1)*D(m,r)/(4*m*m-1)**2 for m in range(1,M+1)))/(1+r)**2
assert normalized_second==spectral and normalized_second>F(8,1000)
print('Both centering integrals vanish. Direct Wick and spectral second derivatives agree.')
print('Planar second derivative of the ratio =',normalized_second,'~',float(normalized_second))

# Cubic h=x1*(|x|^2-(d+2)*u), evaluated directly by conditioning on the first coordinate.
# Write T=sum of squares of the other d-1 standard Gaussians. Its mean and variance
# are d-1 and 2(d-1). The covariance with its paired copy is 2(d-1)*c^2.
def cubic(d,r):
    u=1-r*r
    w=d-1-(d+2)*u
    def hh(c):
        return pair(3,3,c)+2*w*pair(3,1,c)+(w*w+2*(d-1)*c*c)*pair(1,1,c)
    dg=27+6*w+w*w+2*(d-1)+4*(d-1)
    assert 3*u*u+(d-1)*u*u-(d+2)*u*u==0
    val=(2*(hh(1)-hh(r))-u*dg)/(u*u)
    assert val==(d+2)*((d+2)*r**4-2*(1+2*r))/(1+r)**2
    return val
for d in range(1,91):
    for r in (F(1,2),F(3,4),F(24,25),F(199,200)):cubic(d,r)
for d,r in [(5,F(24,25)),(14,F(3,4)),(63,F(1,2))]:
    assert cubic(d,r)>0 and cubic(d-1,r)<=0
    print('Cubic dimension',d,'rho',r,'second derivative of ratio',cubic(d,r))
print('PASS')
