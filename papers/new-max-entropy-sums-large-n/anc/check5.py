"""Rational checks for binomial curvature (Section 2.2), a displaced coin (Section 10) and smoothed rounding (Section 4)."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random
rng=Random(514391)
def binomial(j,q):
    return [comb(j,k)*q**k*(1-q)**(j-k) for k in range(j+1)]
num=0
for j in range(2,85):
    for p in [Q(1,31),Q(3,7),Q(1,2),Q(4,5)]:
        law=binomial(j-2,p)
        assert sum(law[k]/(k+1) for k in range(j-1))==(1-(1-p)**(j-1))/((j-1)*p)
        def g(t):return Q(1,t)-Q(1,4*t*t)
        upper=j*(j-1)*sum(law[k]*(g(k+1)+g(j-1-k)) for k in range(j-1))-j/(p*(1-p))
        assert upper<=-Q(1,2)
        num+=1
print('EXACT upper bound on binomial entropy second derivative',num,'samples')
num=0
for m in range(1,71):
    fair=binomial(m,Q(1,2))
    other=binomial(m-1,Q(1,2))+[Q(0)]
    for z in [Q(1,10**26),Q(1,1000),Q(1,5)]:
        moved=[(Q(1,2)+z)*other[k-1]+(Q(1,2)-z)*other[k] for k in range(m+1)]
        assert [w/p for w,p in zip(moved,fair)]==[1+2*z*(Q(2*k,m)-1) for k in range(m+1)]
        assert all(moved[k]+moved[m-k]==2*fair[k] for k in range(m+1))
        assert sum((w-p)**2/p for w,p in zip(moved,fair))==4*z*z/m
        assert sum(k*q for k,q in enumerate(moved))==Q(m,2)+z
        num+=1
print('EXACT displaced coin ratio, even part, mean and chi-squared',num,'cases')
for it in range(750):
    # Values on r equally spaced integers of a nondecreasing odd lift,
    # with a periodic derivative represented by an arbitrary symmetric mass.
    r=rng.randint(2,50)
    n=rng.randint(1,7)
    d=sorted(rng.randint(0,r//2) for i in range(n))
    inc=[rng.randint(0,200) for i in range(r)]
    inc=[inc[i]+inc[-i-1] for i in range(r)]
    if sum(inc)==0:inc=[1]*r
    h=[0]
    for a in inc:h.append(h[-1]+a)
    # Integer computation of the Poincare bounds in units 2*h[r].
    K=h[-1]
    N=1<<n
    T=[0]*n
    H2=J2=eta=piv=0
    for sign in product([-1,1],repeat=n):
        q=sum(a*b for a,b in zip(d,sign))
        twoH=2*(K*(q//r)+h[q%r])
        J2+=(K*sum(sign)-twoH)**2
        H2+=twoH**2
        eta+=max(K*K-twoH**2,0)
        piv+=(twoH-sign[-1]*K)**2
        for i,b in enumerate(sign):T[i]+=twoH*b
    gamma=(n-1)*N*K*K-J2+eta
    assert T==sorted(T) and 0<=T[0]<=T[-1]<=N*K
    assert gamma==2*sum(T)*K-H2-N*K*K+eta
    assert 0<=sum(T)*K-H2<=gamma and 0<=sum(T)*K-N*K*K+eta<=gamma
    assert sum(t*(K*N-t) for t in T)<=2*N*gamma
    assert piv<=40*(gamma+eta) and sum(T[:-1])*K<=40*(gamma+eta)
print('EXACT 750 smoothed lift cubes including degenerate steps and ties')
