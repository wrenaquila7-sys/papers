"""Finite checks for the rounding, score and reflection comparisons. No external libraries, network, or randomness from the environment."""
import cmath, itertools, math, random
from math import comb, log, pi, prod
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, product
rng=random.Random(16161231)

def cube(n,r,d):
    # Integer units: z=2H, j=2J, y=2rY. The pivot for this ordering is the last entry.
    L=1<<n
    T=[0]*n
    h2=hits=j2=jy=p2=w2=wd=0
    for s in product([-1,1],repeat=n):
        q=sum(x*y for x,y in zip(s,d))
        z=2*(q//r)+(q%r!=0)
        j=sum(s)-z
        y=r*sum(s)-2*q
        j2+=j*j; h2+=z*z; hits+=int(q%r==0); jy+=y*j
        p2+=(z-s[-1])**2
        for i,b in enumerate(s): T[i]+=b*z
        # Second rounding H_N=Q is already a lift with constant derivative
        w2+=j*(r*z-2*q); wd+=(z-s[-1])*(r*z-2*q)
    B=L-hits; G=n*L-j2-B
    S=sum(T)
    assert T==sorted(T) and 0<=T[0]<=T[-1]<=L
    assert G==2*S-h2-B and 0<=S-h2<=G and 0<=S-B<=G
    assert sum(t*(L-t) for t in T)<=2*L*(S-h2)
    assert jy<=r*(n*L-B)-2*L*sum(d[:-1])
    assert w2+wd==r*sum(T[:-1])-2*L*sum(d[:-1])
    if d[-1]:
        assert hits<=4*G and p2<=32*G and sum(T[:-1])<=32*G
    return int(hits>0 and d[-1]!=0)
C=E=0
for r in range(2,12):
    for n in range(1,7):
        for d in combinations_with_replacement(range(1+r//2),n):
            E+=cube(n,r,d); C+=1
print('EXACT cube, including ties, pivot and second scale identity:',C,'instances,',E,'with some interior and a hit')

# Ratio inside bracket of log score gaps, row count and curvature. Set exp(-h_d)=1
# (additive constants have to cancel exactly).
C=0
for n in [2,3,4,6,17,49]:
    m=n-1
    for p in map(Fr,['1/2','3/7','8/9']):
        for lam in map(Fr,['0','4/9','1']):
            p0=(m*p+lam)/n
            v=[comb(m,k)*p**k*(1-p)**(m-k) for k in range(n)]
            u=[comb(n,k)*p0**k*(1-p0)**(n-k) for k in range(n+1)]
            odds=(p0/(1-p0))/(p/(1-p))
            for k in range(m):
                assert (v[k]/v[k+1])*(u[k+1]/u[k])==Fr(n-k,n-1-k)*odds
                assert (v[k+1]/v[k])*(u[k+1]/u[k+2])==Fr(k+2,k+1)/odds
                assert v[k]/u[k]==Fr(n-k,n)/(1-p0)*(p/p0)**k*((1-p)/(1-p0))**(m-k)
                C+=1
            for j,x in [(m,v),(n,u)]:
                for k in range(j-1):
                    assert x[k+1]**2/(x[k]*x[k+2])==Fr(k+2,k+1)*Fr(j-k,j-k-1)
for r in range(2,101):
    for s in range(1,r):
        counts=[0,0,0]
        for t in range(r+1):
            counts[0 if t+s<r else 1 if t+s>r else 2]+=1 if t in [0,r] else 2
        assert counts==[2*r-2*s-1,2*s-1,2]
print('EXACT score ratios:',C,'at biased splits, row counts through r=100')
for j in range(1,81):
    moment=lambda t:Fr(sum(comb(j,k)*(2*k-j)**t for k in range(j+1)),1<<j)
    assert moment(2)==j and moment(4)==3*j*j-2*j and moment(6)==15*j**3-30*j*j+16*j
print('EXACT moments through j=80')
C=J=0
for _ in range(2500):
    # Include singular Fourier modes explicitly.
    r=rng.choice([2,3,4,6,9,11,16,17])
    n=rng.randint(2,10)
    k=rng.randint(1,r//2)
    e=[cmath.exp(2j*pi*x*k/r) for x in range(r+1)]
    z=[];a=[];b=[];ms=[];d=[]
    for i in range(n):
        weights=rng.choice([[1]*r+[0],[1]+[0]*(r-1)+[2],[rng.randrange(6) for x in e]])
        if sum(weights)==0:weights[0]=1
        P=[u/sum(weights) for u in weights]
        mu=sum(u*x/r for x,u in enumerate(P))
        b.append(mu-.5)
        d.append(sum(u*min(x/r,1-x/r) for x,u in enumerate(P)))
        z.append(sum(u*v for u,v in zip(P,e)))
        a.append(sum((x/r-mu)*u*v for x,(u,v) in enumerate(zip(P,e))))
        ms.append(sum((x/r-.5)*(P[x]+P[r-x])*.5*v for x,v in enumerate(e)))
        assert abs(ms[-1]-1j*(a[-1]+b[-1]*z[-1]).imag)<1.e-12
    c=d.index(max(d)); w=prod(z); rho=sum(d)-d[c]
    ind=[i for i in range(n) if i==c or abs(z[i])<.5]
    if len(ind)>1:J+=1
    zstar=[t.real for t in z]
    def deriv(A,Z,I):return sum(A[i]*prod(Z[:i]+Z[i+1:]) for i in I)
    q=deriv(a,z,ind); qs=deriv([1j*u.imag for u in a],zstar,ind)
    m=deriv(a,z,range(n)); mst=deriv(ms,zstar,range(n))
    assert abs(q-m)+abs(qs-mst)<=100*(1+k*rho)*abs(w)+1.e-12
    assert abs(qs)**2-abs(q)**2<=100*abs(w)*(abs(z[c])+abs(a[c]))+1.e-12
    f=rng.random()/k; t=min(f,abs(m))
    assert 2*f*abs(mst)-f*f<=2*t*abs(m)-t*t+300*abs(w)*(abs(a[c])+abs(z[c])+f*(1+k*rho))+1.e-12
    C+=1
print('FLOAT reflected derivative, truncation and capped bound:',C,'instances,',J,'with exceptional ordinary factors')
