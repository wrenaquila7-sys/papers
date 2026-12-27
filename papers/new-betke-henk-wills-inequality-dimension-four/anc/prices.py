"""Lower bounds on occupied classes and on areas."""
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
from math import comb
from itertools import product

if not __debug__:raise RuntimeError('enable assertions')

# R is the cost denominator and G is the volume denominator.
# The half sums from paired.cpp are in units of 1/200000.
R=6000000
G=10**9
pairs={}
with open("pair.txt") as fi:
    for line in fi:
        q,k,i,j,e=map(int,line.split())
        assert q in range(4,15) and 1<=k<q and 1<=i<=j<=3*k
        assert 100000<=e<=200000 and (q,k,i,j) not in pairs
        pairs[q,k,i,j]=pairs[q,k,j,i]=e*30
assert len(pairs)==sum((3*k)**2 for q in range(4,15) for k in range(1,q))
@cache
def prices(q,k):
    # Occupied classes are bit sets. Include spans of lengths a,b,c,
    # with an allowed origin t on the third family if c>0.
    def mask(op,a,t=0):
        return sum(1<<(x*q+y) for x,y in product(range(q),repeat=2) if (op(x,y)-t)%q<a)
    hor=[mask(lambda x,y:y,a) for a in range(k+1)]
    ver=[mask(lambda x,y:x,a) for a in range(k+1)]
    diag=[[mask(lambda x,y:x+y,a,t) for t in range(q)] for a in range(k+1)]
    size=[q*q]*(2*q+2);size[0]=0
    for a in range(1,k+1):
        for b in range(k+1):
            for c in range(0,k+1 if b else 1):
                for t in range(-q,q+1) if c else (0,):
                    v=a+b+c
                    if c:
                        span=max(abs(t-a-b+2),abs(t+c-1))
                        if span>q:continue
                        if span==q:v-=1
                    m=(hor[a]|ver[b]|diag[c][t%q]).bit_count()
                    v=min(v,len(size)-1)
                    size[v]=min(size[v],m)
    return [max(min(size[i:]),q*q-comb(2*q+1-i,2)) for i in range(len(size))]
@cache
def bill(q,k,J):
    # Maximize guaranteed output of a formal list at fixed spend.
    p=prices(q,k)
    f=[0]
    for n in range(1,q**3+1):
        f.append(max([f[-1]]+[j+f[n-p[j]] for j in range(1,J+1) if p[j]<=n]))
    return f
def fmin(q,n):
    d=2*q+1-n
    return max(F(q+(n-1)//3,2*q),1-F((d+1)**2+1,2*q*q) if d<=q else F(0))
def load(file="growth.txt"):
    by=defaultdict(list)
    with open(file) as fi:
        for line in fi:
            q,s,k,i,v,p=map(int,line.split())
            assert len(by[q,s,k])==i
            by[q,s,k].append((v,p))
    expected={(q,q+1,q+2) for q in range(4,18)}
    expected.update((q,q+1,q) for q in range(4,22))
    expected.update((q,q+2,q) for q in (5,7,8,9,10,11,12,13))
    assert set(by)==expected
    for (q,s,k),rows in by.items():
        assert len(rows)==s**3-q**3+1
        assert all(G//6<=v<=G and q<=p<=q**3 for v,p in rows)
    return by
