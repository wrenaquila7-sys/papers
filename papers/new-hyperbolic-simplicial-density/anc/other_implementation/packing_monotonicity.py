"""Proof checks for monotonicity of the regular hyperbolic packing density.
All asserted inequalities use rational arithmetic. The last test uses finite differences.
"""
import sys
from fractions import Fraction as Q
from math import comb, prod, isqrt
if __name__ == "__main__" and len(sys.argv) != 1:
    raise SystemExit("usage: python3 packing_monotonicity.py")
if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")

def upper_sqrt(v):
    D=10**12
    return Q(1+isqrt(v.numerator*D**2//v.denominator),D)

def moments(prev,d,K):
    # m_i = mean of (1-Y_d)^i.
    m=[Q(1)]
    p=Q(d*d-1,d*d)
    q=Q(1)
    for i in range(1,K+1):
        q*=p
        m.append((2*i*m[-1]+d*q*prev[i])/(d+2*i))
    return m

def series(d,m,K):
    # b_i = [x^i] B(x), a_i = [x^i] A(x)
    n=d+1
    a=[Q(1)]
    b=[Q(1)]
    f=Q(1)
    for i in range(1,K+1):
        f*=Q(n+2*i-2,2*i)
        b.append(f*sum((-1)**j*comb(i,j)*m[j] for j in range(i+1)))
        a.append(a[-1]*Q(2*i-1,d+2*i))
        assert b[-1]>0
    assert b[1]==Q(n,2*(n+1))
    return a,b,f

def tail(d,K,f):
    n=d+1
    u=Q(n,2)
    i=K+1
    v=prod((u+j)/(n+j) for j in range(i))
    T=2*v*(n+i-1)/(u-1)*(i+(u+i)/(u-2))
    if d>=14:
        return n*Q(d,n)**d*T
    r=Q(17,20) if d<=6 else Q(3,5)
    ratio=r*(i+u)/i
    assert ratio<1
    return n*(Q(d,2)/(1+d*r))**d*T+2*(K+u)*f*r**i/(1-ratio)

def logder(co,x,tau=0):
    v=co[-1]
    g=tau
    for k in range(len(co)-2,-1,-1):
        g=g*x+2*(k+1)*co[k+1]
        v=v*x+co[k]
    return g/v

def check_finite(d,m,K):
    n=d+1
    a,b,f=series(d,m,K)
    r=tail(d,K,f)
    mu=Q(d-1,n*n)
    eta=mu*(1+Q(4*d*d,(d-1)*(d+2)*(d+3)))
    ell=d*mu/((1+eta)*(1+(1-mu/eta)*(upper_sqrt((1+eta)**d)-1)))
    c=Q(n,2*d)
    k=1-c
    def lower(x):
        return ell+k/(1-k*x)+c/(1-k*x)**2*logder(a,c*x/(1-k*x))
    if d>=14:
        grid=[Q(0),Q(1)]
    else:
        ends=[1-Q(1,2**j) for j in range(13)]+[Q(1)]
        grid=[x+(z-x)*t/4 for x,z in zip(ends,ends[1:]) for t in range(4)]+[Q(1)]
    slack=min(lower(x)-logder(b,z,r) for x,z in zip(grid,grid[1:]))
    assert slack>Q(37 if d<=6 else 140 if d<=13 else 24,1000),(d,float(slack))
    print(f'd={d:2d} K={K:3d} intervals={len(grid)-1:2d} gap > {slack*10**6//1:6d}/10^6')

def high_tail(K=20):
    n=65
    u=Q(n,2)
    i=K+1
    v=prod((u+j)/(n+1+j) for j in range(i))
    tail=2*Q(66,65)*v*(n+i)/u*(i*(i+1)+2*(i+1)*(u+i)/(u-1)+2*(u+i)*(u+i+1)/((u-1)*(u-2)))
    assert tail<Q(1,50)
    print('large dimension derivative tail < 1/50')

def verify():
    m=[Q(1)]*193
    values=[]
    for d in range(1,105):
        n=d+1
        K=192 if d<=6 else 64 if d<=63 else 20
        m=moments(m,d,K)
        if 4<=d<=63:
            check_finite(d,m,K)
        if d>=64:
            _,b,_=series(d,m,20)
            S=sum(2*i*x for i,x in enumerate(b))
            values.append((Q(19,10)-S)*d**20*prod(n+1+2*j for j in range(20)))
    assert len(values)==41
    for j in range(41):
        assert values[0]>0, (j,values[0])
        values=[z-x for x,z in zip(values,values[1:])]
    print('all 41 initial forward differences are positive')
    high_tail()
if __name__=='__main__':
    verify()
