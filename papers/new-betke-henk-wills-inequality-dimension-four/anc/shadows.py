"""Exact list of possible projection supersets in a bounded case."""
from itertools import combinations,product

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def hull(ps):
    ps=sorted(set(ps))
    def side(xs):
        t=[]
        for p in xs:
            while len(t)>=2 and cross(t[-2],t[-1],p)<=0:t.pop()
            t.append(p)
        return t[:-1]
    return side(ps)+side(ps[::-1])

def inside(H,p):
    return all(cross(a,b,p)>=0 for a,b in zip(H,H[1:]+H[:1]))

def cliques(G,P,N):
    if not P and not N:
        yield []
        return
    u=max(P|N,key=lambda x:len(P&G[x]))
    for v in sorted(P-G[u]):
        for xs in cliques(G,P&G[v],N&G[v]):
            yield [v]+xs
        P=P-{v}
        N=N|{v}

def projections(q,triangle,holes,R):
    T=hull(triangle)
    assert len(T)>=3 and all(max(map(abs,v))<R for v in T)
    field=list(product(range(-R,R+1),repeat=2))
    W=[p for p in field if tuple(x%q for x in p) in holes]
    core={p for p in field if inside(T,p)}
    assert not core.intersection(W)
    free=set()
    outer={}
    for p in field:
        if p in core:continue
        H=hull(T+[p])
        Z=[w for w in W if inside(H,w)]
        if not Z:free.add(p)
        if max(map(abs,p))==R:outer[p]=set(Z)
    # Every elementary boundary interval has a common obstruction.
    for p,A in outer.items():
        for b in [(p[0]+1,p[1]),(p[0],p[1]+1)]:
            if b in outer and not A&outer[b]:
                raise ValueError(("boundary unproved",p,b))
    points=core|free
    H=hull(points)
    W=[w for w in W if inside(H,w)]
    def conflict(X):
        H=hull(X)
        for w in W:
            if inside(H,w):return H,w
    G={x:set() for x in free}
    for x,y in combinations(free,2):
        if not conflict(T+[x,y]):
            G[x].add(y);G[y].add(x)
    sols=set()
    # Pairwise compatibility suffices by fanning from a point inside T.
    for c in cliques(G,free,set()):
        X=frozenset(core|set(c))
        assert not conflict(X)
        sols.add(X)
    C=sorted([sorted(X) for X in sols if not any(X<Y for Y in sols)],key=lambda x:(-len(x),x))
    for X in C:
        H=hull(X)
        assert [x for x in field if inside(H,x)]==X
    return core,points,C
