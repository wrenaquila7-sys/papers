# Exact double description over Z[sqrt5] in homogeneous coordinates.
# A cone is a list of rays (v, tight) with v a tuple of D pairs (a,b) of ints (value a+b sqrt5), tight = bitmask of constraints with h.v=0.
from math import gcd
from q5 import sgn,Q5,q
def zrow(row):
    # list of Q5 -> primitive integer pairs (positive scaling)
    row=[q(x) for x in row]; L=1
    for x in row: L=L*x.d//gcd(L,x.d)
    v=[(x.a*(L//x.d),x.b*(L//x.d)) for x in row]
    return norm(v)
def norm(v):
    g=0
    for a,b in v:
        g=gcd(g,a); g=gcd(g,b)
        if g==1: return tuple(v)
    if g==0: return tuple(v)
    return tuple((a//g,b//g) for a,b in v)
def canon(v):
    # divide the whole ray by its (positive) homogeneous coordinate t: canonical representative of the vertex, small integers
    (a,b)=v[0]
    if a==0 and b==0: return norm(v)
    N=a*a-5*b*b; s=1 if N>0 else -1
    return norm([((x*a-5*y*b)*s,(y*a-x*b)*s) for x,y in v])
def dot(h,v):
    A=B=0
    for (a,b),(c,d) in zip(h,v):
        if (a or b) and (c or d):
            A+=a*c+5*b*d; B+=a*d+b*c
    return (A,B)
def add_con(rays,h,bit):
    """intersect cone with h.v>=0; returns new ray list"""
    pos=[];zer=[];negs=[]
    for v,t in rays:
        d=dot(h,v); s=sgn(*d)
        if s>0: pos.append((v,t,d))
        elif s<0: negs.append((v,t,d))
        else: zer.append((v,t|bit))
    if not negs: return [(v,t) for v,t,_ in pos]+zer
    out=[(v,t) for v,t,_ in pos]+zer
    if not pos: return out
    alltight=[t for _,t in rays]
    for v1,t1,d1 in pos:
        for v2,t2,d2 in negs:
            c=t1&t2
            # combinatorial adjacency: no third ray is tight on all of c
            k=0
            for t in alltight:
                if t&c==c:
                    k+=1
                    if k>2: break
            if k==2:
                e=(-d2[0],-d2[1])                  # >0
                w=[]
                for (a,b),(c_,d_) in zip(v1,v2):
                    # e*v1 + d1*v2
                    w.append((e[0]*a+5*e[1]*b+d1[0]*c_+5*d1[1]*d_, e[0]*b+e[1]*a+d1[0]*d_+d1[1]*c_))
                out.append((canon(w),c|bit))
    return out
def cone_from(H0,D):
    """initial simplicial cone from D independent rows H0 (exact inverse); bits 0..D-1"""
    M=[[Q5(a,b) for a,b in h] for h in H0]
    n=D; A=[r[:]+[q(1) if i==j else q(0) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        iv=A[c][c].inv(); A[c]=[x*iv for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    full=(1<<n)-1
    return [(canon(zrow([A[r][n+c] for r in range(n)])), full&~(1<<c)) for c in range(n)]
def verts(rays):
    """homogeneous coordinate 0 is t"""
    out=[]
    for v,t in rays:
        iv=Q5(*v[0]).inv(); out.append(tuple(Q5(a,b)*iv for a,b in v[1:]))
    return out
def rank(vs):
    """affine dimension of a list of points (Q5 tuples)"""
    if not vs: return -1
    M=[[a-b for a,b in zip(v,vs[0])] for v in vs[1:]]; r=0; n=len(vs[0])
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=M[r][c].inv()
        for i in range(r+1,len(M)):
            if M[i][c]!=0:
                f=M[i][c]*iv; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        r+=1
        if r==len(M): break
    return r
if __name__=='__main__':
    # test: 4-cube, cross-polytope, random polytopes against scipy
    import random, itertools, numpy as np
    def poly(H,D=5,L=100):
        box=[[q(L)]+[q(1) if i==j else q(0) for j in range(D-1)] for i in range(D-1)]+[[q(L)]+[q(-1)]*(D-1)]
        rows=[zrow(r) for r in box]; rays=cone_from(rows,D)
        for k,h in enumerate(H): rays=add_con(rays,zrow(h),1<<(D+k))
        return rays
    cube=[[q(1)]+[q(s) if i==j else q(0) for j in range(4)] for i in range(4) for s in (1,-1)]
    R=poly(cube); print('4-cube vertices',len(R),'(16)')
    cross4=[[q(1)]+[q(s) for s in S] for S in itertools.product((1,-1),repeat=4)]
    R=poly(cross4); print('4-cross-polytope vertices',len(R),'(8)')
    from scipy.spatial import HalfspaceIntersection, ConvexHull
    random.seed(3); ok=0
    for tr in range(60):
        H=[]
        for _ in range(14):
            H.append([Q5(random.randint(3,9),random.randint(0,3))]+[Q5(random.randint(-9,9),random.randint(-4,4)) for _ in range(4)])
        H+=cube and [[q(3)]+r[1:] for r in cube]
        R=poly(H); V=np.array([[float(x) for x in v] for v in verts(R)])
        hs=np.array([[-float(x) for x in h[1:]]+[-float(h[0])] for h in H])
        I=HalfspaceIntersection(hs,np.zeros(4)).intersections
        I=I[np.lexsort(np.round(I,7).T)]; 
        U=[]; 
        for x in I:
            if not any(np.abs(x-u).max()<1e-7 for u in U): U.append(x)
        assert len(U)==len(V) and all(min(np.abs(v-u).max() for u in U)<1e-7 for v in V),(len(U),len(V)); ok+=1
    print('random polytopes agree with scipy:',ok)
    # degenerate: slice to a lower-dimensional polytope
    R=poly(cube+[[q(0),q(1),q(1),q(0),q(0)],[q(0),q(-1),q(-1),q(0),q(0)]]); print('cube n {x1+x2=0}: vertices',len(R),'(8) rank',rank(verts(R)))
