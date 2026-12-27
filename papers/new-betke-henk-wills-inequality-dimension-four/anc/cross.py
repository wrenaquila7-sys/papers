"""Supersets of planar shadows with two misses at five."""
from itertools import combinations,combinations_with_replacement,product
from shadows import hull,inside,cliques

def shape(a,b):
    H=hull([(0,b),(5,b),(a,0),(a,5)])
    core={p for p in product(range(6),repeat=2) if inside(H,p)}
    W=set(product(range(5),repeat=2))-{(x%5,y%5) for x,y in core}
    opts=[P for P in combinations(sorted(W),2) if a!=b or list(P)<=sorted((y,x) for x,y in P)]
    return H,core,W,opts

def aligned(P):
    return next((i for i in [0,1] if P[0][i]==P[1][i]==0),None)

def box(H,W,opts,R=29):
    for i in range(-R,R):
        for j in [-R,R]:
            for p,r in [((i,j),(i+1,j)),((j,i),(j,i+1))]:
                A=hull(H+[p]);B=hull(H+[r])
                z=set()
                for x,y in product(range(min(0,p[0]),max(5,r[0])+1),range(min(0,p[1]),max(5,r[1])+1)):
                    w=x%5,y%5
                    if w in W and w not in z and inside(A,(x,y)) and inside(B,(x,y)):z.add(w)
                for P in opts:
                    if aligned(P) is None:assert z.intersection(P)

def hits(H,W):
    # Scan integer rows. Intersect the signed edge halfplanes there.
    y0=min(p[1] for p in H);y1=max(p[1] for p in H)
    xmin=min(p[0] for p in H);xmax=max(p[0] for p in H)
    edges=[(a,b,c-a,d-b) for (a,b),(c,d) in zip(H,H[1:]+H[:1])]
    bad={}
    for y in range(y0,y1+1):
        lo=xmin;hi=xmax
        for x0,t,dx,dy in edges:
            if dy>0:hi=min(hi,x0+(dx*(y-t))//dy)
            if dy<0:lo=max(lo,x0-(dx*(y-t))//(-dy))
        for x in range(lo,min(hi+1,lo+5)):
            w=x%5,y%5
            if w in W:bad[w]=x,y
        if len(bad)==len(W):break
    return bad

def build(a,b,verbose=False):
    H,core,W,opts=shape(a,b)
    box(H,W,opts)
    field=list(product(range(-66,67),repeat=2))
    clear={w:set() for w in W}
    for p in field:
        if p in core:continue
        bad=hits(hull(H+[p]),W)
        for w in W-bad.keys():clear[w].add(p)
    cache={}
    def blocked(p,r):
        k=(p,r) if p<r else (r,p)
        if k not in cache:cache[k]=set(hits(hull(H+[p,r]),W))
        return cache[k]
    ans=set()
    for pair in opts:
        P=set(pair)
        X=clear[pair[0]]&clear[pair[1]]
        i=aligned(pair)
        if i is None:
            X={p for p in X if max(map(abs,p))<=29}
            need=None
        else:
            assert (a,b)[i]!=0
            need={p for p in X if not 0<=p[i]<=5}
            X=need|{p for p in X-need if any(not P&blocked(p,r) for r in need)}
        G={x:set() for x in X}
        for x,y in combinations(X,2):
            if not P&blocked(x,y):
                G[x].add(y);G[y].add(x)
        sols=set()
        for c in cliques(G,X,set()):
            Y=frozenset(core|set(c))
            if need is not None and not (need&Y):continue
            assert not hits(hull(Y),P)
            sols.add(Y)
        if verbose:print(a,b,pair,len(X),len(sols),flush=True)
        ans.update(sols)
    lists=[]
    for Y in sorted(ans,key=lambda x:(-len(x),sorted(x))):
        if any(Y<=U for U in lists):continue
        K=hull(Y)
        # Full lattice hull can be used even if a smaller list resulted.
        V=frozenset(p for p in product(range(min(x for x,y in Y),max(x for x,y in Y)+1),
                                        range(min(y for x,y in Y),max(y for x,y in Y)+1)) if inside(K,p))
        assert Y<=V and len({(x%5,y%5) for x,y in V})<=23
        lists.append(V)
    return core,[sorted(X) for X in lists],len(opts)

if __name__=='__main__':
    for a,b in combinations_with_replacement(range(3),2):
        T,C,k=build(a,b)
        print(a,b,k,len(C),len(C[0]),flush=True)
