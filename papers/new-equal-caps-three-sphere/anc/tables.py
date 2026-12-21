"""Fixed point interval code for the radial series.
Python 3.8+ standard library.  Run with assertions enabled.
"""
from math import isqrt
if not __debug__:
    raise RuntimeError("Run without -O")

# Each endpoint is an integer in units of 1/S, with directed rounding.
S = 10**1260
class I:
    __slots__ = 'l', 'h'
    def __init__(self,l,h):
        assert type(l) is type(h) is int and l<=h
        self.l,self.h = l,h
    def __neg__(x): return I(-x.h,-x.l)
    def __add__(x,y):
        if type(y) is int: return I(x.l+y*S,x.h+y*S)
        return I(x.l+y.l,x.h+y.h)
    __radd__ = __add__
    def __sub__(x,y): return x + (-y)
    def __rsub__(x,y): return (-x) + y
    def __mul__(x,y):
        if type(y) is int:
            return I(x.l*y,x.h*y) if y>=0 else I(x.h*y,x.l*y)
        if x.l>=0 and y.l>=0: return I((x.l*y.l)//S,-((-x.h*y.h)//S))
        p=(x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h)
        return I(min(p)//S,-((-max(p))//S))
    __rmul__ = __mul__
    def inv(x):
        assert x.l*x.h>0
        return I(S*S//x.h,-((-S*S)//x.l))
    def __truediv__(x,y):
        if type(y) is int and y>0: return I(x.l//y,-((-x.h)//y))
        return x*iv(y).inv()
    def __rtruediv__(x,y): return x.inv()*y
    def sqrt(x):
        assert x.l>=0
        return I(isqrt(x.l*S),1+isqrt(x.h*S))
    def __pow__(x,n):
        assert type(n) is int and n>=0
        if n==0: return iv(1)
        z=x**(n//2)
        return z*z*x if n%2 else z*z
    def __repr__(x):
        # Shorten for display, still rounding outwards.
        base=10**12
        def show(z):
            units,decimals=divmod(abs(z),base)
            return ('-' if z<0 else '')+f'{units}.{decimals:012d}'
        return '['+show(x.l*base//S)+','+show(-((-x.h*base)//S))+']'

def iv(x):
    if type(x) is I: return x
    assert type(x) is int
    return I(S*x,S*x)

def pos(*xs):
    for x in xs: assert x.l>0,x

def rat(n,d): return iv(n)/d
# polynomial and power series utilities
def add(x,y):
    return [(x[i] if i<len(x) else iv(0))+(y[i] if i<len(y) else iv(0)) for i in range(max(len(x),len(y)))]
def mul(x,y):
    p=[iv(0)]*(len(x)+len(y)-1)
    for i,u in enumerate(x):
        for j,v in enumerate(y): p[i+j]+=u*v
    return p
def scale(x,k):return [v*k for v in x]
def quot(x,y):
    z=[]; r=1/iv(y[0])
    for i,u in enumerate(x):
        z.append((u-sum(y[j]*z[i-j] for j in range(1,min(len(y),i+1))))*r)
    return z
def invsqrt(x,N):
    z=[1/iv(x[0]).sqrt()];r=1/iv(x[0])
    for i in range(1,N+1):
        z.append(-sum((2*i-j)*x[j]*z[i-j] for j in range(1,min(len(x),i+1)))*r/(2*i))
    return z
def deriv(x):return [i*x[i] for i in range(1,len(x))]
def integ(x,c=0):return [iv(c)]+[z/(i+1) for i,z in enumerate(x)]
def line(x):return str(x.l*10**22//S)+' '+str(-((-x.h*10**22)//S))
def send(*fs,tail,nder=1,maxn=550):
    for x in fs:
        # pad all discarded derivatives through nder
        w=0
        for i in range(len(x)-1,-1,-1):
            u=max(abs(x[i].l),abs(x[i].h))*max(i,1)**nder
            if w+u>tail:break
            w+=u
        assert i<=maxn and all(z.h-z.l < S//10**17 for z in x[:i+1])
        print(i+1,'terms',x[0],flush=True)
        print(i+1,*(line(z) for z in x[:i+1]),file=out)
def make(t):
    a=rat(4,3); b=rat(3,2); c=rat(2,3)
    d=1-c; p=a.sqrt(); q1=(1-t).sqrt()
    term=iv(1); D=term
    for j in range(4400):
        term=term*t*2*(j+2)/(2*j+5);D+=term
    D+=I(0,2)
    J=-3/t*(q1*q1)*(1+D*t*2/3)
    print('D1,t',D,t)
    print(line(D),file=out)
    N=1400
    # z=(p-r)/(p-cr); Wd=(Ud-D1/q)/(y-1)
    l=[iv(1),-c];m=[iv(1),iv(-1)]
    L=mul(l,l);M=mul(m,m)
    Q=invsqrt(add(L,scale(M,-a*t)),N+1)
    gap=add(scale(M,a),scale(L,-1))
    def div(x):return quot(mul(x,L)[:N+1],gap)
    rq=scale(mul(m,Q)[:N+1],p)
    ue=div(scale(add([iv(-1)],scale(rq,q1)),2))
    we=div(add(ue,scale(rq,-1/q1)))
    # r J_D / q; initial value via D(a)
    term=iv(1); Da=term
    for j in range(7800):
        term=term*t*a*2*(j+2)/(2*j+5); Da+=term
    Da+=I(0,S//10**1220)
    JD0=-3/t*p*(1-t*a).sqrt()*(1+Da*t*a*2/3)
    JD=integ(scale(quot(Q[:N],l),3*p*d/t),JD0)
    ud=div(add(JD,scale(rq,-J)))
    wd=div(add(ud,scale(rq,-D)))
    def solve(F):
        z=[]
        for i,f in enumerate(F):
            v=f
            if i>0:v+=((i-1)*(1+3*c)+1)*z[-1]
            if i>1:v-=(i-2)*c*(1+c)*z[-2]
            z.append(v/(2*i+1))
        return z
    for u,w in [(ue,we),(ud,wd)]:
        A=solve(scale(mul(l,u)[:N+1],1/p))
        B=solve(add(scale(mul(l,w),1/p),scale(mul(mul(l,L),deriv(A)),-1/d))[:N])
        send(u,w,A[:N],B,tail=rat(1,10**15).l,nder=2)
    # low, x=3(y-a), Z=1/(q*(y-1)) etc.
    N=350
    Z=scale(quot(invsqrt([1-t*a,-t/3],N),[iv(1),iv(1)]),3)
    Az=[z/(2*i+1) for i,z in enumerate(Z)]
    Wz=scale(quot(Z,[iv(1),iv(1)]),3)
    Bz=[z/(2*i+1) for i,z in enumerate(add(Wz,scale(deriv(Az),6*a))[:-1])]
    # Z and Az used also for the fourth component W=Z
    print(N,file=out)
    for h in (Z,Az,Wz,Bz):print(*(line(z) for z in h[:N]),file=out)
    # Taylor at 1 for Gamma(r), C(r) etc with x=3(r-1)
    z=[iv(1),rat(1,3)]
    fp=mul(z,invsqrt(mul(z,[1-t,-t/3]),64))[:65]
    C=integ(scale(fp,rat(1,2)),D*q1)
    Gamma=integ(add(scale(fp,q1),[iv(-1)]))
    send(C,Gamma,tail=1,nder=1)
    # V=(b-y)/(b-a), upper region
    n=64; y=[b,a-b]; q=[1-b*t,t*(b-a)]
    f=scale(mul(y,invsqrt(mul(y,q),n))[:n+1],b)
    E=quot(invsqrt(mul(y,q),n),y)
    Z=quot(invsqrt(q,n),[b-1,a-b])
    print(n,file=out)
    for x in (f,E,Z):print(*(line(z) for z in x[:n]),file=out)
if __name__=='__main__':
 with open('tab.txt','w') as out:
    make((3-iv(5).sqrt())/8)
    make(rat(1,2))
 # Numerical majorants used in the truncation arguments.
 assert 2**4400>10**1260
 assert 3*10**1220*2**7801<3**7801
 assert 10**15*1400**2*10**15*20*100**1400<108**1400
 assert 100*1401**2*100<95*1400**2*108
 assert 10**14*1000*350**3*83**348*10 <100**348
 assert 83*351**3<90*350**3
 assert 10**15*5000*2**65 < 5**65
 assert 10**13*10**11*2**64 < 5**64
 assert 10**13*10**9 < 3**64
 print("tables PASS")
