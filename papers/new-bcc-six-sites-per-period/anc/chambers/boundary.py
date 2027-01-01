
"""Orientable cyclic sector identifications with a rank two period graph."""
from itertools import permutations,product
from fractions import Fraction
from collections import Counter
import sys

def partitions(n,k):
    def add(a,t):
        if len(a)==n:
            if t==k and a[-1]!=0:yield a
            return
        z=n-len(a)
        for i in range(t if z<=k-t else 0,min(t+1,k)):
            if not a or i!=a[-1]:
                yield from add(a+[i],max(t,i+1))
    yield from add([],0)
def cycles(p):
    seen=set()
    for a in range(len(p)):
        if a in seen:continue
        c=[a]
        seen.add(a)
        while p[c[-1]]!=a:
            v=p[c[-1]]
            assert v not in seen
            seen.add(v);c.append(v)
        yield c
def choices(a,k):
    seq=[[i for i,u in enumerate(a) if u==b] for b in range(k)]
    for ps in product(*(list(permutations(g[1:])) for g in seq)):
        q=[0]*len(a)
        for g,v in zip(seq,ps):
            u=(g[0],)+v
            for i,j in zip(u,u[1:]+u[:1]):q[i]=j
        yield tuple(q)
def sym(p):
    n=len(p)
    for r in range(n):
        yield tuple((p[(i-r)%n]+r)%n for i in range(n))
        v=[0]*n
        for i,j in enumerate(p):v[(r-j)%n]=(r-i)%n
        yield tuple(v)
def offsets(a,p,c):
    rep=[i for i,u in enumerate(a) if a.index(u)!=i]
    A=[[Fraction(int(i in h)-int(p.index(i) in h)) for i in rep] for h in c]
    piv=[]
    for j in range(len(rep)):
        r=len(piv)
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        A[r]=[x/A[r][j] for x in A[r]]
        for i in range(len(A)):
            if i!=r:A[i]=[x-y*A[i][j] for x,y in zip(A[i],A[r])]
        piv.append(j)
    free=[j for j in range(len(rep)) if j not in piv]
    assert len(free)==2
    result=[]
    for j in free:
        v=[0]*len(a);v[rep[j]]=1
        for i,k in enumerate(piv):
            assert A[i][j].denominator==1
            v[rep[k]]=-int(A[i][j])
        result.append(v)
    return result
def main(n,k=6):
    cnt=Counter();seen=set()
    for a in partitions(n,k):
        for p in choices(a,k):
            if p in seen:continue
            seen.update(sym(p))
            c=list(cycles([(u-1)%n for u in p]))
            if len(c)!=n-k-1:continue
            assert min(map(len,c))>=2
            x,y=offsets(a,p,c)
            v=len(set(zip(a,x,y)))
            if v+6-k<8:continue
            cnt[tuple(sorted(map(len,c))),v]+=1
            print(*a,*x,*y,*p)
    print(n,k,sum(cnt.values()),sorted(cnt.items()),file=sys.stderr)
if __name__=='__main__':
    main(*map(int,sys.argv[1:]))

