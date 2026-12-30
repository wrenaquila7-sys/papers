"""Arb verification independent of the floating search and the fan checker."""
from flint import arb as A,ctx
from pathlib import Path
from itertools import combinations
from collections import Counter
from hashlib import sha256
import re
if not __debug__:raise RuntimeError
ctx.prec=224
here=Path(__file__).resolve().parent
table=(here.parents[2]/'stage2/repair/opp2.dat').read_bytes()
assert sha256(table).hexdigest()=='a4da085fbf4aeb02d164c54a301bb2f1bafc5631415f92a3a8826484574130e7'
P=[[A(int(x))/10**8 for x in y.split()]for y in table.splitlines()]
G=[[A(int(x))/10**6 for x in re.findall('-?[0-9]+',y)]for y in
   (here.parents[2]/'stage1/prices.h').read_text().splitlines()[1:8]]
assert len(P)==42 and all(len(r)==15 for r in P)
assert len(G)==7 and all(len(r)==31 for r in G)
for j in (5,6,7):
    G[3][j]=A('.75').sqrt()*sum(row[18]for row in G[:3])+48*A('1.8').sqrt()/25*A('.15')+(j-6)*A('.228049')
pi=A.pi();Z=A(0)
db=5*A(5).sqrt()*pi/24
mu=db*(A(5)/12+25/(4*pi)*(1-2/A(3).sqrt()))
edges=[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
central=[(0,1,2+j,2+(j+1)%4) for j in range(4)]
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sq(x):return dot(x,x)
def d2(x,y):return sq(sub(x,y))
def cross(x,y):
    a,b,c=x;d,e,f=y
    return (b*f-c*e,c*d-a*f,a*e-b*d)
def sphere(q):
    u=[sub(x,q[0]) for x in q[1:]]
    dual=[cross(u[i-2],u[i-1])for i in range(3)]
    det=dot(u[0],dual[0])
    assert abs(det)>0
    v=[sum(sq(x)*y[j] for x,y in zip(u,dual))/(2*det) for j in range(3)]
    c=tuple(a+b for a,b in zip(q[0],v))
    for f in q:assert d2(f,c).overlaps(sq(v))
    return c,sq(v),abs(det)
def interp(X,row):
    u=40*X-30
    values=[row[j]+(row[j+1]-row[j])*(u-j) for j in range(30)if not (u<j or u>j+1)]
    v=values[0]
    for w in values[1:]:v=v.union(w)
    return v
def Gs(X,t):
    w0,w1,w2,w3,w4=[interp(X,r) for r in G[:5]]
    e=t-pi/2
    def clip(r):return e.max(-3*r).min(r)
    h=(7*w3/6).max((7*(X-A('.75'))).min(A('.83')))
    ref={4:w0*e+w1*clip(A('.012'))+w2*clip(A('.045')),6:w3*(t-pi/3),7:h*(t-2*pi/7)}
    b=4*(1-2*X/3).sqrt().atan()
    if t>b:ref[3]=w4*(2*pi/3-t)
    else:assert t<b,(X,t,b)
    return ref
def fan_wedge(q,mask,high=False):
    T=[3*d2(q[i],q[j])/8 for i,j in edges]
    def angle(i,j):
        w=sub(q[j],q[i])
        u,v=[cross(w,sub(q[f],q[i]))for f in range(4)if f not in (i,j)]
        return (dot(u,v)/(sq(u)*sq(v)).sqrt()).acos()
    t=[angle(a,b)for a,b in edges]
    if high:
        assert t[0].overlaps(pi/2)
        t[0]=pi/2  # perpendicular rays by construction
    _,R2,det=sphere(q)
    assert R2.overlaps(A(1))
    Y=A(27).sqrt()/(4*mu)*(sum(t)-2*pi-db*det/4)
    l4=A('.43')*(pi/2-t[0]);l6=A('.8')*(t[0]-pi/3)
    def minimum(d):
        a=min(d,key=lambda i:d[i].mid())
        assert all(d[a]<v for i,v in d.items() if a!=i),d
        return a,d[a]
    if mask==0:
        assert not high
        assert all(A('.75')<x<A('1.5') for x in T)
        assert all(x<A('1.35375') or y<pi/2 for x,y in zip(T,t))
        assert all(x<A('1.275126') or y<A('1.70') for x,y in zip(T,t))
        vals=[minimum(Gs(x,y)) for x,y in zip(T,t)]
        g=[v for i,v in vals]
        return l4-g[0]+(Y+sum(g))/6,'unflagged '+str([i for i,v in vals])
    assert (mask&1)==0
    ref=Gs(T[0],t[0])
    def contrast(u,v,w,z):return [u-v+w-z,u+v-w-z,u-v-w+z]
    adj=(2,5,4,3)
    a,b,c,d=bits=[mask>>i&1 for i in adj]
    J=((0,1,1,2),(1,3,4,5),(1,4,3,5),(2,5,5,6))
    row=2*J[3-a-2*b][3-c-2*d]+(mask>>1&1)
    X=[8*(x-1) for x in T];x,y=X[:2]
    h=contrast(*(X[i]/2 for i in adj))
    vec=[1,x,y,5*t[0]-2*pi,5*t[1]-2*pi,3*Y]+[i*j for i,j in zip(h,contrast(*bits))]+[x*x,y*y,x*y]+[i*i for i in h]
    def R(a):return dot(vec,P[a+row])
    ref.update({4:l4+R(28),6:l6+R(14)})
    i,v=minimum(ref)
    return l4-v,'marked row %d choice %d'%(row,i)
def low():
    a=2/A(5).sqrt();rho=1/A(5).sqrt()
    h,k,z,w=map(A,('.82093973172','.59523145046','.1100505786','.18289502'))
    assert 0<pi-2*h-k<pi/2
    def radius(m,t):
        d=rho*m.cos()
        return d+(a*a+d*d-t*t).sqrt()
    r=radius(h,z);l=radius(k,w);x=r*(h+k).cos();y=r*(h+k).sin()
    u=rho*(pi-2*h-k).cos()
    n=x+u;N=n*n+z*z
    t=((A(52)/15-r*r-z*z-a*a)/2-n*u)/N
    s=((a*a+u*u)/N-t*t).sqrt()
    c,b=u+n*t+z*s,-z*t+n*s
    assert y>0 and x>0 and c>0 and b>0 and c.overlaps(radius(pi-2*h-k,b))
    Q=[(Z,Z,-a),(Z,Z,a),(x,-y,-z),(l,Z,-w),(x,y,-z),(-c,Z,-b)]
    for j in [2,4]:assert (3*d2(Q[j],Q[5])/8).overlaps(A('1.3'))
    return Q
def seed(fix):
    # Interpret positive widths as exact binary rationals before normalization.
    def rational(t):
        n,d=float.fromhex(t).as_integer_ratio()
        return A(n)/d
    row=[rational(v) for v in (here/'seed.txt').read_text().splitlines()[1].split()]
    assert len(row)==16 and row[1].is_zero() and row[2]==4 and all(v<0 for v in row[12:])
    X=A('1.2') if fix else row[3]
    a=(2*X/3).sqrt();rho=(1-2*X/3).sqrt()
    beta=[u+rational((1.e-15).hex())for u in row[4:8]]
    h=[pi*u/sum(beta)for u in beta]
    assert all(0<t<pi/2 for t in h)
    phi=[-h[0]-h[1],Z,h[1]+h[2],h[1]+2*h[2]+h[3]]
    Q=[(Z,Z,-a),(Z,Z,a)]
    for v,z,t in zip(h,row[8:12],phi):
        d=rho*v.cos()
        r=d+(a*a+d*d-z*z).sqrt()
        Q.append((r*t.cos(),r*t.sin(),-z))
    assert all(d2(x,y)<A('1e-14') for x,y in zip(Q,low()))
    return Q
def star(fan):
    Q=fan+[tuple(map(A,x.split())) for x in (here/'full.txt').read_text().splitlines()]
    S=[tuple(map(int,x.split())) for x in (here/'full.tet').read_text().splitlines()]
    assert len(Q)==33 and all(len(x)==3 for x in Q) and len(S)==83
    assert len(set(map(frozenset,S)))==len(S) and S[:4]==central
    assert set().union(*map(set,S))==set(range(len(Q)))
    d=min(d2(a,b).lower() for a,b in combinations(Q,2))
    assert d>A('2.0004'),d
    triangles=Counter();degree=Counter()
    slack=empty=det=A(1000)
    for i,u in enumerate(S):
        assert len(set(u))==len(u)==4 and 0<=min(u)<6 and max(u)<len(Q)
        c,r,D=sphere([Q[j] for j in u])
        det=det.min(D)
        if i<4:assert r.overlaps(A(1))
        else:slack=slack.min(1-r)
        for j,p in enumerate(Q):
            if j not in u:empty=empty.min(d2(c,p)-r)
        triangles.update(combinations(sorted(u),3))
        degree.update(combinations(sorted(u),2))
    assert slack>A('.0004') and empty>A('.223') and det>A('1.88')
    assert all(v==2 or (v==1 and min(k)>=6)for k,v in triangles.items())
    print('STAR',len(Q),len(S),'min d^2',d.str(16),'min new 1-R^2',slack.str(16),'min power',empty.str(16),'min abs det',det.str(16))
    counts=Counter(triangles.values())
    sizes=[sum(j in u for u in S)for j in range(6)]
    assert counts=={2:141,1:50} and sizes==[20,24,22,24,22,20]
    print('triangles',counts,'stars',sizes)
    rows=[[degree[a,j]for j in range(2,6)]for a in (0,1)]+[[degree[tuple(sorted(u[2:]))]for u in central]]
    print('degrees',degree[0,1],rows)
    assert degree[0,1]==4 and rows==[[6,5,6,6],[6]*4,[5,5,4,4]]
    word=[];total=Z
    for u in central:
        m=sum((degree[tuple(sorted((u[i],u[j])))]==5)<<k for k,(i,j) in enumerate(edges))
        v,label=fan_wedge([Q[j] for j in u],m)
        print(u,m,label,v.str(18));word.append(m);total+=v
    assert word==[18,6,0,0]
    print('2211 normalized',(5*total/2).str(23))
    assert A('.00484937')<5*total/2<A('.00484939')
def high(X,angle=Z,show=True):
    a=(2*X/3).sqrt();rho=(1-a*a).sqrt()
    # Heights of v0 and v3 attain the separation constraint exactly.
    def extreme(h):
        d=rho*h.cos();B=a*a+d*d
        l=(1-a*a-d*d)/B;w=(1-l*l).sqrt()
        r=d+d*l+a*w;z=-a*l+d*w
        assert z>0 and r>1
        assert (r*r+(a-z)*(a-z)).overlaps(A(2))
        return r,z
    h=pi/4+angle;k=pi/4-angle
    r,z=extreme(h);s,t=extreme(k)
    assert 0<h<pi/2 and 0<k<pi/2
    # Other two heights vary independently. Only radial and separation bounds needed.
    for H in [h,k]:
        u=A('.16');d=rho*H.cos()
        v=d+(a*a+d*d-u*u).sqrt()
        assert v>1 and v*v+(a-u)*(a-u)>2
    # All adjacent link pairs have squared length >2 by orthogonality and r_i>1.
    assert (2*a)**2>2
    g=Gs(X,pi/2)
    assert g[4].contains(0) and all(v>0 for i,v in g.items()if i!=4)
    assert X>A('1.30') and all(G[i][j].is_zero() for i in range(3) for j in range(22,31))
    q=[(Z,Z,-a),(Z,Z,a),(Z,-s,-t),(r,Z,z)]
    v,label=fan_wedge(q,2,True)
    if show: print('1112',X.str(18),angle.str(9),'a',a.str(12),'z0',z.str(12),'z3',(-t).str(12),label,'B',v.str(16),'normalized',(5*v).str(19))
    return 5*v
if __name__=='__main__':
    for name,Q in [('symmetric',low()),('search chart fixed T=1.2',seed(True)),('search chart binary T',seed(False))]:
        print(name)
        star(Q)
    w=high(A('1.36031575'))
    assert A('.00772673')<w<A('.00772675')
    w=high(A('1.35375'))
    assert A('.00869877')<w<A('.00869878')
    # Also include the asymmetric half-widths near the adversary's point.
    X=A('1.36031575','2e-9')
    assert X>A('1.35375')
    high(A('1.36031575163'),A('-.000004862'))
    n=1024
    vals=[high(X,A('5e-6')*A(2*i+1-n,1)/n,False)for i in range(n)]
    a=min(v.lower()for v in vals);b=max(v.upper()for v in vals)
    print('1112 family normalized bounds',a.str(15),b.str(15),'on',n,'closed subintervals')
    assert A('.007726')<a<b<A('.007728')
