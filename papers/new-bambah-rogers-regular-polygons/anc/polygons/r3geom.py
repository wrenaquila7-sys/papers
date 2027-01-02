from fractions import Fraction as F
from itertools import product, combinations, permutations
def neg(p): return (-p[0],-p[1])
def add(p,q):return (p[0]+q[0],p[1]+q[1])
def sub(p,q):return (p[0]-q[0],p[1]-q[1])
def mul(t,p):return (t*p[0],t*p[1])
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def edges(P):return tuple(sub(b,a) for a,b in zip(P,P[1:]+P[:1]))
def area(T):return det(*edges(T)[:2])
def canonical(P):return tuple((F(x),F(y)) for x,y in P)
def serialize(P):return [[str(x),str(y)] for x,y in P]
def sides(C):
    normals=[(-y,x) for x,y in edges(C)]
    return [(n,dot(n,c)) for c,n in zip(C,normals)]

def contained(C,P):return all(dot(x,n)>=h for x in P for n,h in sides(C))
def check(C,P,Q):
    assert len(P)==len(Q)==3 and len(C)>=3
    assert all(dot(n,x)>h for i,(n,h) in enumerate(sides(C)) for j,x in enumerate(C) if (j-i)%len(C)>1)
    assert area(P)==area(Q)>0 and contained(C,P) and contained(C,Q)
    assert all(add(p,q)==add(P[0],Q[0]) for p,q in zip(P,Q))

def normalize(C,P,Q):
    f,g,_=edges(P);d=det(f,g)
    def norm(L):return tuple((det(x,g)/d,det(f,x)/d) for x in L)
    return norm(C),norm(P),norm(Q)

def contacts(C,T):
    return [[i for i,(n,h) in enumerate(sides(C)) if dot(n,t)==h] for t in T]
def vec(T):
    return tuple(y for x in edges(T)[:2] for y in x)
def images(P,Q):
    for T in (P,Q):
        for t in permutations(T):
            yield vec(t)
def raw(C):
    """Directed boundary tetrahedra up to permutations. No parallel sides case first."""
    n=len(C)
    N=[v for v,h in sides(C)]
    E=edges(C)
    seg=[(C[i],C[(i+1)%n]) for i in range(n)]
    for i,j,k in combinations(range(n),3):
        if min(det(N[i],N[j]),det(N[j],N[k]),det(N[k],N[i]))<=0:continue
        for order in permutations(range(3)):
            pos=[0,0,0]
            def val():
                return vec(tuple(seg[ind][t] for ind,t in zip([i,j,k],pos)))
            seq=[val()]
            for a in order:pos[a]=1;seq.append(val())
            yield tuple(seq)
    for i,e in enumerate(E):
        # One point on side i, another maximising inward distance from it.
        # When the opposite face is also a segment, move the base along
        # the faces until an endpoint reaches a corner OR the third point
        # reaches the boundary. The second case is handled below.
        h=[dot(p,N[i]) for p in C]
        ids=[j for j in range(n) if h[j]==max(h)]
        for j in ids:
            for k in range(1,n-1):
                a,b,c=C[0],C[k],C[k+1]
                V=[vec((x,C[j],y)) for x in seg[i] for y in (a,b,c)]
                for t in range(3):
                    yield tuple(V[:t+1]+V[3+t:])
        if len(ids)==2:
            j,=set(k for k in ids if (k+1)%n in ids)
            if i<j:
                for k in range(n):
                    if k in [i,j]:continue
                    for order in permutations(range(3)):
                        pos=[0,0,0]
                        def val():
                            return vec(tuple(seg[ind][t] for ind,t in zip([i,j,k],pos)))
                        seq=[val()]
                        for a in order:pos[a]=1;seq.append(val())
                        yield tuple(seq)
def inface(V,P,cone=False):
    # Barycentric containment for the star subdivision. V is four vertices
    # on a hyperplane, with zero not on the hyperplane.
    T=V+(((0,)*4,) if cone else ())
    if any(x<min(t) or x>max(t) for x,t in zip(P,zip(*T))):return None
    if P in V:return None
    a=[list(row)+[p] for row,p in zip(zip(*V),P)]
    for j in range(4):
        ix=next((k for k in range(j,4) if a[k][j]),None)
        if ix is None:return None
        a[j],a[ix]=a[ix],a[j]
        pivot=a[j][j]
        a[j]=[v/pivot for v in a[j]]
        for k in range(4):
            if k!=j and a[k][j]:
                a[k]=[v-a[k][j]*w for v,w in zip(a[k],a[j])]
    coeff=[r[-1] for r in a]
    if cone:
        if min(coeff)<0 or sum(coeff)>=1:return None
        return coeff+[1-sum(coeff)]
    if min(coeff)<0 or sum(coeff)!=1:return None
    return coeff
def facets(C,P,Q):
    anchors=list(images(P,Q))
    def cut(V):
        for W in anchors:
            b=inface(V,W)
            if b:
                for j,x in enumerate(b):
                    if x:yield from cut(V[:j]+(W,)+V[j+1:])
                return
        yield V
    for V in raw(C):yield from cut(V)
def top(C,P,Q):
    # radial extension, 0 last
    anchors=list(images(P,Q))
    for simplex in facets(C,P,Q):
        S=simplex+((F(0),)*4,)
        # Interior equality triangles can occur when one orientation
        # of the pair fits without touching the boundary.
        candidates=[(W,inface(simplex,W,True)) for W in anchors]
        candidates=[(W,b) for W,b in candidates if b]
        if candidates:
            assert len(candidates)==1
            W,b=candidates[0]
            for j,x in enumerate(b):
                if x:yield S[:j]+(W,)+S[j+1:]
        else:yield S
