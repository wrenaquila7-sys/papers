"""Gaussian moments, Fourier projections, row identities and binomial estimates. Random tests use a fixed seed."""
from fractions import Fraction as F
from itertools import product
from math import comb,factorial,lgamma,log,pi,e,exp,sqrt,fsum
import random,cmath
rng=random.Random(12162026)
def moment(k):return 0 if k%2 else factorial(k)//(factorial(k//2)*2**(k//2))
def power(a,b):
    return sum(s*t*moment(i+j) for i,s in enumerate(a) for j,t in enumerate(b))
h=[3,0,-6,0,1]
assert power(h,h)==24 and all(power(h,[0]*j+[1])==0 for j in range(4))
assert -F(2,12)+F(24,2*12**2)==-F(1,12)
assert -F(2,12)+F(15,30)-F(3,4)+F(1,3)==-F(1,12)
assert 4*F(2,1)*F(1,4)>F(11,10)**2
assert F(1,16)-3*F(1,4)**2==-F(1,8)
assert (1-F(1,20))*F(11,10)>=1
print('EXACT standard Gaussian H4 moments, variance and score constants verified')
class R:
    """Exact complex rational arithmetic in the subset required below."""
    def __init__(self,x,y=0):self.x,self.y=F(x),F(y)
    def __mul__(self,t):return R(self.x*t.x-self.y*t.y,self.x*t.y+self.y*t.x)
    def __add__(self,t):return R(self.x+t.x,self.y+t.y)
    def abs2(self):return self.x**2+self.y**2
def mul(arr):
    x=R(1)
    for y in arr:x=x*y
    return x
def add(arr):
    x=R(0)
    for y in arr:x=x+y
    return x
C=0
for l in [1,2,3,5]:
    for _ in range(100):
        z=[R(rng.choice([-2,-1,0,1,2]),rng.choice([-2,-1,1,2])) for i in range(l)]
        v=[R(rng.randint(-5,5),rng.randint(-5,5)) for i in range(l)]
        a=[x*y for x,y in zip(z,v)]
        w=mul(z).abs2()
        for k in range(1,l+1):
            q=add(a[i]*mul(z[:i]+z[i+1:]) for i in range(k))
            r=add(R(0,a[i].y)*mul([R(t.x) for t in z[:i]+z[i+1:]]) for i in range(k))
            assert q.abs2()==w*add(v[:k]).abs2()
            assert r.abs2()<=w*(add(v[:k]).y**2+sum(t.x**2 for t in v[:k]))
            if k==2:
                assert max(0,r.abs2()-q.abs2())**2<=4*w*(a[0]*a[1]*mul(z[2:])).abs2()
            C+=1
print('EXACT partial derivative projection and pair estimate:',C,'rational cases')
C=0
for r in range(2,23):
    for _ in range(3):
        a=[rng.randrange(1,20) for i in range(r)]
        mu=[F(i,sum(a)) for i in a]
        tau=1-mu[0]
        mean=sum(mu[k]*k for k in range(r))/r
        tv=[F(j,r)-F(1,2) for j in range(r)]; v=[F(0)]+tv[1:]
        def osc(v):return [sum(mu[i]*v[j-i] for i in range(r))-v[j] for j in range(r)]
        A=osc(v);At=osc(tv)
        assert At==[sum(mu[j+1:])-mean for j in range(r)]
        assert sum((x-y)**2 for x,y in zip(At,A))<=tau*tau
        assert all(sum(mu[j+1:r-j])==At[j]-At[r-1-j] for j in range(r//2))
        for j in range(r):
            def mean_shift(i):
                s=(j-i)%r
                return F(i,r)+(F(s,r) if s else F(1,2))-F(j,r)-F(i,r)
            assert sum(mu[i]*mean_shift(i) for i in range(r))-(F(1,2) if j==0 else 0)==A[j]
            C+=1
print('EXACT CDF, residue and mean identities:',C,'rows')
def hbin(j):
    return fsum((comb(j,k)/2**j)*(j*log(2)-log(comb(j,k))) for k in range(j+1))
def logmass(j,k,p):return log(comb(j,k))+k*log(p)+(j-k)*log(1-p)
for n in (16,32,64,128,256,512):
    m=n-1; hn=hbin(n); hm=hbin(m)
    assert abs(n*n*(hn-.5*log(pi*e*n/2))+1/12)<1/n
    for y in (-.9,0,.9):
        p=.5+y/n; p0=(m*p+.5)/n; a=2/(m+2)
        v=[-logmass(m,k,p)-hm-a*((k-m*p)**2-m/4) for k in range(n)]
        u=[-logmass(n,k,p0)-hn-a*((k-n*p0)**2-n/4) for k in range(n+1)]
        assert min(v[i-1]+v[i+1]-2*v[i] for i in range(1,m))>-1.e-10
        for k in range(m):
            x=k-m*p
            if abs(x)>m/4:continue
            assert abs(v[k+1]-v[k])<100*((1+abs(x))/n**2+abs(x)**3/n**3)
            assert abs(u[k]-v[k]-(1-4*x*x/m)/(2*m))<100*((1+abs(x))/n**2+(x**2+abs(x)**3)/n**3)
print('FLOAT binomial asymptotics, remainder convexity and row-zero expansions through n=512')
