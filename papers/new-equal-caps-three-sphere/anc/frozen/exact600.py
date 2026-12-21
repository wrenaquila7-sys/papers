"""Exact arithmetic for the degree-17 bound. Q(a,b) is a+b*phi."""
from fractions import Fraction as F
from math import comb
class Q:
    def __init__(s,a=0,b=0):
        s.a,s.b=(a.a,a.b) if isinstance(a,Q) else (F(a),F(b))
    def __add__(s,o):
        o=Q(o);return Q(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s):return Q(-s.a,-s.b)
    def __sub__(s,o):return s+(-o)
    def __rsub__(s,o):return -s+o
    def __mul__(s,o):
        o=Q(o);return Q(s.a*o.a+s.b*o.b,s.a*o.b+s.b*(o.a+o.b))
    __rmul__=__mul__
    def __truediv__(s,o):
        o=Q(o);return s*Q(o.a+o.b,-o.b)*F(1,o.a**2+o.a*o.b-o.b**2)
    def __pow__(s,j):
        r=Q(1)
        for _ in range(j):r=r*s
        return r
    def pos(s):
        x=2*s.a+s.b
        if x>=0:return (s.b>=0 and (x or s.b)) or x*x>5*s.b*s.b
        return s.b>0 and x*x<5*s.b*s.b
    def zero(s):return s.a==s.b==0
    def __float__(s):return float(s.a+s.b*((1+5**.5)/2))
f=Q(0,1)
def add(*pp):
    r=[Q()]*max(map(len,pp))
    for p in pp:
        for i,t in enumerate(p):r[i]=r[i]+t
    return r
def mul(*pp):
    r=[Q(1)]
    for p in pp:
        t=[Q()]*(len(p)+len(r)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(r):t[i+j]=t[i+j]+x*y
        r=t
    return r
def compose(p,l,d):
    r=[p[-1]]
    for x in p[-2::-1]:r=add(mul(r,[l,d]),[x])
    return r
def ev(p,l):
    r=Q(0)
    for x in p[::-1]:r=r*l+x
    return r
def bern(p,l,h,N=1):
    n=len(p)-1
    d=(Q(h)-l)/N
    for k in range(N):
        u=compose(p,l+d*k,d)
        for j in range(n+1):
            yield sum(u[i]*F(comb(j,i),comb(n,i)) for i in range(j+1))
def lower(p,l,h,B,N=1):
    L=list(bern(p,l,h,N))
    print('Bernstein lower',float(l),float(h),min(map(float,L)),'target',float(B))
    assert all((t-B).pos() for t in L)
def upper(p,l,h,B,N=1):
    L=list(bern(p,l,h,N))
    print('Bernstein upper',float(l),float(h),max(map(float,L)),'target',float(B))
    assert all((B-t).pos() for t in L)
S=[[Q(1)],[Q(0),Q(1)]]
while len(S)<=17:S.append(add([0]+S[-1],mul([-1],S[-2])))
def cheb(p):
    r=[Q(0)]*len(p)
    for i in range(len(p)-1,-1,-1):
        r[i]=p[i]
        p=add(p,mul([-r[i]],S[i]))
    assert all(v.zero() for v in p)
    return r
# reference distance distribution
for j in range(1,18):
    M=sum(m*(ev(S[j],t)+ev(S[j],-t)) for t,m in [(2,1),(f,12),(1,20),(f-1,12),(0,15)])
    assert M.zero()==(j!=12)
R=mul([2,1],*([[f,1],[0,1],[-1,0,1],[f-2,0,1]]*2))
R0=ev(R,f)
rho=compose(R,f,1)[1]/R0
assert (10-rho).pos() and rho.pos()
T=mul(R,[-f,1])
for e,U,V in [(0,F(-187,100),F(217,250)),(F(1,50),F(-1908,1000),F(888,1000))]:
    W=[Q(1)-U*f**2-V*f**3,0,U,V]
    base=add(mul(R,[e]),mul(T,W))
    slope=-cheb(base)[12]/cheb(mul(T,[-f,1]))[12]
    W=add(W,mul([slope],[-f,1]))
    print('W',e,list(map(float,W)))
    assert (ev(W,f)-1).zero()
    coeff=cheb(add(mul(R,[e]),mul(T,W)))
    print('Chebyshev',list(map(float,coeff)))
    assert all(c.zero() if j==12 else c.pos() for j,c in enumerate(coeff))
    lower(W,-2,0,F(1,50),4)
    lower(W,0,f,F(99,100),4)
    X=compose(R,f,2)
    Qp=mul([Q(1)/R0],X,compose(W,f,2))
    Pp=mul([Q(1)/R0],X,add([1],mul([0,-2*rho],compose(W,f,2))))
    assert (Pp[0]-1).zero() and Pp[1].zero() and (Qp[0]-1).zero()
    for j in range(8):upper(Qp[1:],F(j,40) if j else F(-1,64),F(j+1,40) if j<7 else 1-f/2,[15,17,18,21,23,26,31,34][j])
    upper(Pp[2:],F(-1,64),1-f/2,0,4)
print('PASS')
