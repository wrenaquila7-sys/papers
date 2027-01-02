"""The remark on quarter-convex polygons in Section S14.1 of the supplement. Rational arithmetic, no price is used.
Vertices and sides are numbered from 0, and side i starts at vertex i."""
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def corners(C):
    # vertices o with neighbours a,b such that C lies in the parallelogram spanned by a-o and b-o
    out=[]
    for i,o in enumerate(C):
        u=sub(C[(i+1)%len(C)],o);v=sub(C[i-1],o);d=det(u,v)
        if all(0<=det(sub(x,o),v)<=d and 0<=det(u,sub(x,o))<=d for x in C):out.append(i)
    return out
def graph(points):
    # vertices of the graph of f, where 0<=y<=f(x) is the union of the rectangles [0,x]x[0,y] over the hull of the points
    top=max(y for x,y in points);H=[]
    for z in sorted(set(points)|{(F(0),top)}):
        if H and H[-1][0]==z[0]:H.pop()
        while len(H)>1 and det(sub(H[-1],H[-2]),sub(z,H[-1]))>=0:H.pop()
        H.append(z)
    assert H[0]==(0,top) and all(p[1]>=q[1]>=0 for p,q in zip(H,H[1:]))
    return H
def largest(H):
    # maximum of g(s,t)=s f(s)+(t-s) f(t) for 0<=s<=t<=w. On a cell, where both f(s)=as+b and f(t)=ct+d are linear,
    # g is a quadratic polynomial. Its maximum is at a vertex or at a stationary point of an edge or of the interior.
    # A line of stationary points meets the boundary, so singular systems can be omitted.
    best=F(0);P=[(p[0],q[0],(q[1]-p[1])/(q[0]-p[0])) for p,q in zip(H,H[1:])];P=[(l,r,a,p[1]-a*l) for (l,r,a),p in zip(P,H)]
    for i,(l,r,a,b) in enumerate(P):
        for m,n,c,d in P[i:]:
            Z=[(s,t) for s in (l,r) for t in (m,n)]+[(l,l),(r,r)]
            if c:Z+=[(s,(c*s-d)/(2*c)) for s in (l,r)]
            if a:Z+=[((c*t+d-b)/(2*a),t) for t in (m,n)]+[(-b/(2*a),-b/(2*a))]
            e=c*(4*a-c)
            if e:Z.append(((2*c*(d-b)-c*d)/e,(c*(d-b)-2*a*d)/e))
            best=max([best]+[s*(a*s+b)+(t-s)*(c*t+d) for s,t in Z if l<=s<=r and m<=t<=n and s<=t])
    return best
def enlargements(C,h):
    # pairs of sides whose lines serve as axes, with an unchanged value of h_s
    out=[];n=len(C)
    for i,j in combinations(range(n),2):
        v=sub(C[(i+1)%n],C[i]);w=sub(C[(j+1)%n],C[j]);e=abs(det(v,w))
        if e:
            a=largest(graph([(det(v,sub(x,C[i])),det(w,sub(x,C[j]))) for x in C]))/e
            assert a>=h
            if a==h:out.append((i,j))
    return out
if __name__=='__main__':
    data=json.loads(Path('prices.json').read_text())
    records=[v for k,v in data.items() if k.split('/')[0] in ('poly3','hard3')]+[json.loads(Path('sym3/kite.json').read_text())]
    direct=[];extra=[]
    for r in records:
        C,P,Q=([tuple(map(F,x)) for x in r[k]] for k in 'CPQ')
        h=det(sub(P[1],P[0]),sub(P[2],P[0]))
        # opposite triangles in C, so h_s(C) is at least h
        assert h>0 and all(sub(P[k],P[0])==sub(Q[0],Q[k]) for k in range(3))
        assert all(det(sub(C[i],C[i-1]),sub(x,C[i-1]))>=0 for i in range(len(C)) for x in C+P+Q)
        o=corners(C);E=enlargements(C,h)
        if o:direct.append(r['name']);assert E
        elif E:extra.append(r['name'])
        print(r['name'],len(C),'corners',o,'sides',E)
    assert (len(records),len(direct),len(extra))==(35,12,5)
    print('QUARTER-CONVEX',len(direct),*direct)
    print('ENLARGED',len(extra),*extra)
