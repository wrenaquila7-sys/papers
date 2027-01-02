"""EXACT classification of unit-step simple cycles for Section S3 of the supplement.
Python standard library, rational convex clipping.
"""
from itertools import product,combinations
from fractions import Fraction as F
def add(p,q):return tuple(x+y for x,y in zip(p,q))
def sub(p,q):return tuple(x-y for x,y in zip(p,q))
def scale(a,p):return tuple(a*x for x in p)
def dot(p,q):return sum(x*y for x,y in zip(p,q))
def width(x,y):return max(abs(x),abs(y),abs(x-y))
def clip(P,r): # points (x,y,1), r is >=0
    Q=[]
    for i,b in enumerate(P):
        a=P[i-1]
        c,d=dot(a,r),dot(b,r)
        if c*d<0:Q.append(add(a,scale(c/(c-d),sub(b,a))))
        if d>=0:Q.append(b)
    return list(dict.fromkeys(Q))
def test(side):
    # Sorted fractional coordinates 1-x >= y >= x-y >= 0.
    A,B,C=(F(0),F(0),F(1)),(F(1,2),F(1,2),F(1)),(F(2,3),F(1,3),F(1))
    P=[A,B] if side else [A,B,C]
    s=(F(1,3),F(1,3)) if side else (F(1,2),F(1,3))
    unit=[(1,0),(0,1),(-1,-1),(-1,0),(0,-1),(1,1)]
    G={p:[] for p in product(range(-3,4),repeat=2) if width(*add(p,s))<=2}
    for p in G:
        G[p]=[add(p,u) for u in unit if add(p,u) in G]
    def lists(path):
        for q in G[path[-1]]:
            if q==path[0] and len(path)>2 and path[1]<path[-1]:
                yield path
            if q>path[0] and q not in path:yield from lists(path+[q])
    def form(p,q):
        x,y=q; a,b=p
        t=(y,-x,a*y-b*x)
        if dot(t,s+(1,))<0:t=scale(-1,t)
        assert all(dot(t,v)>=0 for v in P)
        return t
    bad=[];num=0;excess=0
    for a in G:
        for L in lists([a]):
            num+=1
            n=len(L)
            q=[sub(L[i+1-n],L[i]) for i in range(n)]
            h=[form(p,v) for p,v in zip(L,q)]
            R=[(0,0,-n)]
            for v in h:R[0]=add(R[0],v)
            if max(dot(R[0],p) for p in P)<=0:continue
            excess+=1
            pairs={(i,i-1) for i in range(n)}
            pairs.update((i,j) for i,j in combinations(range(n),2) if add(q[i],q[j])==(0,0))
            R.extend(sub((0,0,3),add(h[i],h[j])) for i,j in sorted(pairs))
            Q=P
            for r in R:
                Q=clip(Q,r)
                if not Q:break
            # Strict positivity of every row at once iff each is
            # positive somewhere on the clipped convex hull (average).
            if Q and all(max(dot(r,p) for p in Q)>0 for r in R):bad.append(L)
    print('side',side,'nodes',len(G),'cycles',num,'possible excess before matches',excess,'after',bad)
    assert bad==([] if side else [[(0,-1),(0,0),(0,1),(1,1),(1,0)]])
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    test(False);test(True)
