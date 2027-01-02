"""Finite-mesh verifier. Standard Python integers. Run with assertions."""
from itertools import combinations
import json

def det(e,f):return e[0]*f[1]-e[1]*f[0]
def dot(e,f):return e[0]*f[0]+e[1]*f[1]
def neg(e):return (-e[0],-e[1])
def add(e,f):return (e[0]+f[0],e[1]+f[1])

def box(N,h):
    # Normals in positive circular order, with gaps less than pi. Check that the
    # origin is strictly feasible and that all vertices lie in the square [-2,2]^2.
    assert all(v<0 for v in h)
    assert all(det(x,y)>0 for x,y in zip(N,N[1:]+N[:1]))
    # Positive cross products as we traverse the cycle rule out any containing
    # closed half-plane, also if the angles were to wind more than once.
    vertices=set()
    for i,j in combinations(range(len(N)),2):
        a,b=N[i];c,d=N[j];p,q=h[i],h[j]
        z=a*d-b*c
        if z==0:continue
        x=p*d-q*b;y=a*q-c*p
        if z<0:z=-z;x=-x;y=-y
        if all(A*x+B*y>=k*z for (A,B),k in zip(N,h)):
            vertices.add((i,j))
            assert max(abs(x),abs(y))<=2*z
    assert all((i,i+1) in vertices for i in range(len(h)-1))
    assert (0,len(N)-1) in vertices

def elimination(N):
    L=[(i,j,-c,a,a*d-c*b) for i,(a,b) in enumerate(N) for j,(c,d) in enumerate(N) if a>0 and c<0]
    L.extend((i,i,1,0,b) for i,(a,b) in enumerate(N) if a==0)
    # for i in L, inequality is beta_i y >= rhs_i
    assert min(k[-1] for k in L)<0<max(k[-1] for k in L)
    def feasible(values):
        p=q=r=s=0
        for i,j,u,v,d in L:
            w=u*values[i]+v*values[j]
            if d>0:
                if not q or w*q>p*d:p,q=w,d
            elif d<0:
                if not s or -w*s<r*(-d):r,s=-w,-d
            elif w>0:return False
            if q and s and p*s>r*q:return False
        return True
    return feasible

def check(N,h,data):
    m=data['m'];scale=data['scale'];assert scale>0
    ok=elimination(N)
    price={}
    for x,y,t in data['price']:
        assert type(t)==int and (x,y) not in price and (x,y)!=(0,0)
        price[(x,y)]=t
        price[(-x,-y)]=-t
    S=[v*m for v in h]
    E={}
    for x in range(-4*m,4*m+1):
        for y in range(-4*m,4*m+1):
            if not (x or y):continue
            f=[max(0,-a*x-b*y) for a,b in N]
            if ok([a+b for a,b in zip(S,f)]):E[(x,y)]=f
    assert all(neg(e) in E for e in E)
    U=frozenset(((m,0),(0,m),(-m,-m)))
    anchors=[U,frozenset(neg(e) for e in U)]
    rows=hits=0
    # Iterate over first step e and endpoint g. Steps e,g-e,-g.
    for e,l in E.items():
        for g,k in E.items():
            f=add(g,neg(e));r=neg(g)
            D=det(e,g)
            if f not in E or D<0:continue
            if e>f or e>r or (D==0 and f>r):continue
            if not ok([p+max(q,u) for p,q,u in zip(S,l,k)]):continue
            rows+=1
            loss=(m*m-D)*scale-sum(price.get(v,0) for v in (e,f,r))
            if frozenset((e,f,r)) in anchors:
                assert loss==0
                hits+=1
            else:
                assert 10*loss>=scale,(e,f,r,D,loss)
    assert hits==2 and rows==data['rows'],(hits,rows,data['rows'])
    # Any zero edge forces the other two to be opposite, so the same strict
    # inequality is immediate. Collinear permutations give identical tests.
    return m,rows,len(E)//2
if __name__=='__main__':
    assert __debug__
    with open('shapes_exact.json') as f:examples=json.load(f)
    for trial,d in enumerate(examples):
        N,h=d['N'],d['h']
        box(N,h)
        for test in d['tests']:
            m,rows,n=check(N,h,test)
            print('EXACT trial',trial,'sides',len(N),'mesh',m,'rows',rows,'edges',n,flush=True)
