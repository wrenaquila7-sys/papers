"""Full fan boxes near the three numerical lows. Arb affine enclosures in up to 19 coordinates."""
from flint import arb as A,ctx
from pathlib import Path
import re,sys
ctx.prec=140
pi=A.pi()
db=5*A(5).sqrt()*pi/24
mu=db*(A(5)/12+25/(4*pi)*(1-2/A(3).sqrt()))
om=A(27).sqrt()/(4*mu)
Z=A(0);one=A(1);zeroone=Z.union(one)
G=[[A(int(i))/10**6 for i in re.findall('-?[0-9]+',s)] for s in Path('prices.h').read_text().splitlines()[1:-1]]
assert len(G)==7 and set(map(len,G))=={31}
for j in (5,6,7):
    G[3][j]=A('.75').sqrt()*sum(row[18] for row in G[:3])+48*A(2).sqrt()/25*A('.9').sqrt()*A('.15')+(j-6)*A('.228049')
P=[[A(int(i))/10**8 for i in s.split()] for s in Path('equal/safe6.dat').read_text().splitlines()]
assert len(P)==42 and set(map(len,P))=={15}
ends=[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
def other(root):
    a,b=ends[root];x,y=ends[root^1]
    return [ends.index((i,j)) if (i,j) in ends else ends.index((j,i)) for j in (x,y) for i in (a,b)]
neighbors=list(map(other,range(6)))
types=[[0,1,1,2],[1,3,4,5],[1,4,3,5],[2,5,5,6]]
def contrasts(l):
    a,b,c,d=l
    return [a-b+c-d,a+b-c-d,a-b-c+d]
class J:
    def __init__(s,v,g=None,e=Z):
        s.v=A(v)
        s.g=[Z]*n if g is None else g
        s.e=e
        s.r=e+sum(abs(t) for t in s.g)
        assert s.r.is_finite() and s.v.is_finite()
    def box(s):return s.v+A(0,s.r.upper())
    def __add__(s,t):
        if not isinstance(t,J):return J(s.v+t,s.g,s.e)
        return J(s.v+t.v,[x+y for x,y in zip(s.g,t.g)],s.e+t.e)
    __radd__=__add__
    def __neg__(s):return J(-s.v,[-x for x in s.g],s.e)
    def __sub__(s,t):return s+(-t)
    def __rsub__(s,t):return t+(-s)
    def __mul__(s,t):
        if not isinstance(t,J):return J(s.v*t,[t*x for x in s.g],s.e*abs(t))
        return J(s.v*t.v,[t.v*x+s.v*y for x,y in zip(s.g,t.g)],
                 abs(s.v)*t.e+abs(t.v)*s.e+s.r*t.r)
    __rmul__=__mul__
    def function(s,v,d,e=Z):return J(v,[d*t for t in s.g],abs(d)*s.e+e)
    def sqrt(s):
        assert s.box()>0
        h=s.v.sqrt()
        return s.function(h,1/(2*h),(s.r/(h+s.box().sqrt()))**2/(2*h))
    def cos(s):return s.function(s.v.cos(),-s.v.sin(),s.r*s.r/2)
    def sin(s):return s.function(s.v.sin(),s.v.cos(),s.r*s.r/2)
    def clip(s,l,u):
        x=s.box()
        if x<l:return J(l)
        if x>u:return J(u)
        if x>l and x<u:return s
        return s.function(s.v.max(l).min(u),zeroone)
    def low(s,closed=False):
        b=s.g[1:k+1]
        mid=sorted([t.mid() for t in b])[k//2] if closed else Z
        v=s.v-s.e-abs(s.g[0])-sum(abs(t-mid) for t in b)
        v-=sum(abs(t) for t in s.g[1+k:1+2*k])
        v+=sum(t.min(Z) for t in s.g[1+2*k:])
        assert v.is_finite()
        return v.lower()
def variable(i,v,r):
    a=[Z]*n;a[i]=r
    return J(v,a)
def arc(q,p):
    # atan2(q,p) via the first term of the complex logarithm
    assert q.box()>0
    d=p.v*p.v+q.v*q.v
    h=d.sqrt();w=(p.r*p.r+q.r*q.r).sqrt()
    assert w<h
    return J(A.atan2(q.v,p.v),[(p.v*y-q.v*x)/d for x,y in zip(p.g,q.g)],
        (p.e+q.e)/h+w*w/(2*h*(h-w)))
def interp(x,row):
    # Use any piece touching x for the centre value, the hull of all possible slopes.
    y=x.box();assert y>A('.75') and y<A('1.5')
    u=40*(x.v-A('.75'));z=40*(y-A('.75'))
    a=G[row];g=None;v=None
    for j in range(30):
        if z<j or z>j+1:continue
        m=a[j+1]-a[j]
        g=m if g is None else g.union(m)
        if not(u<j or u>j+1):
            val=a[j]+m*(u-j)
            v=val if v is None else v.union(val)
    return x.function(v,40*g)
def cheap(choices):
    # Lower support for pointwise minimum. Select the centre winner and
    # subtract the largest possible loss from switching to any other option.
    y=min(choices,key=lambda v:v.v.mid())
    return y+min([Z]+[(v-y).low() for v in choices if v is not y])
def refs(T,t,point=False):
    h=interp(T,3)
    a=t-pi/2
    g4=interp(T,0)*a+interp(T,1)*a.clip(A('-.036'),A('.012'))+interp(T,2)*a.clip(A('-.135'),A('.045'))
    g6=h*(t-pi/3)
    # h7 is bounded below and above using intervals in this test.
    h7=(7*h.box()/6).max((7*(T.box()-A('.75'))).min(A('.83')))
    g7=(t-2*pi/7)*h7
    other=[g7]
    sure=[g4,g6,g7]
    lim=4*(one-2*T.box()/3).sqrt().atan()
    if not t.box()<lim:
        p3=interp(T,4)*(2*pi/3-t)
        other.append(p3)
        if t.box()>lim:sure.append(p3)
    if point:
        assert t.box()>lim or t.box()<lim
        a=sure[0].v
        for y in sure[1:]:a=a.min(y.v)
        return other,J(a),J(a)
    return other,cheap(other+[g4,g6]),min(sure,key=lambda v:v.v.mid())
def geometry(i,x,b,z,e):
    j=(i+1)%k
    a=(x*(A(2)/3)).sqrt();rho=(1-x*(A(2)/3)).sqrt()
    def trans(l):
        d=rho*(b[l]+e[l]).cos()
        return d+(a*a-z[l]*z[l]+d*d).sqrt()
    r=trans(i);s=trans(j);v=z[i];w=z[j]
    t=b[i]+b[j]+e[j]-e[i]
    c=t.cos();u=t.sin()
    Q=(r-s)*(r-s)+2*r*s*(1-c)+(v-w)*(v-w)
    vol=a*r*s*u
    lens=[x,Q*A('.375'),None,None,None,None]
    ang=[t,None,None,None,None,None]
    h=[]
    for sign,l,m in [(1,2,4),(-1,5,3)]:
        p=a+sign*v;q=a+sign*w
        U=r*r+p*p;V=s*s+q*q
        lens[l]=U*A('.375');lens[m]=V*A('.375')
        g=r*q-c*s*p;h.append(g)
        ang[l]=arc(u*s*U.sqrt(),g);ang[m]=arc(u*r*V.sqrt(),s*p-c*r*q)
    ang[1]=arc(2*vol*Q.sqrt(),u*u*s*s*(r*r-a*a+v*v)-h[0]*h[1])
    Y=(sum(ang)-2*pi-vol*(db/2))*om
    return lens,ang,Y
def costs(lens,ang,Y,point=False):
    X=[8*(t-1) for t in lens];U=[5*t-2*pi for t in ang]
    L4=[(pi/2-t)*A('.43') for t in ang];L6=[(t-pi/3)*A('.8') for t in ang]
    G=[refs(x,t,point) for x,t in zip(lens,ang)]
    H=[[a*A('.5') for a in contrasts([X[j] for j in nb])] for nb in neighbors]
    common=[]
    for i in range(6):
        j=i^1
        x=X[i];y=X[j]
        common.append([J(1),x,y,U[i],U[j],3*Y]+H[i]+[x*x,y*y,x*y]+[a*a for a in H[i]])
    def value(i,f,which):
        bits=[f[m] for m in neighbors[i]]
        a,b,c,d=bits
        t=2*types[3-a-2*b][3-c-2*d]+f[i^1]
        r=P[14*which+t].copy()
        for j,g in enumerate(contrasts(bits)):r[6+j]*=g
        # Combine the affine terms first. No approximation to a coefficient.
        terms=[(p,y) for p,y in zip(r,common[i]) if not p.is_zero()]
        return J(sum((p*y.v for p,y in terms),Z),[sum((p*y.g[j] for p,y in terms),Z) for j in range(n)],sum((abs(p)*y.e for p,y in terms),Z))
    def calc(m):
        f=[(m>>i)&1 for i in range(6)]
        if k!=5:
            if m:return -value(0,f,1 if k==6 else 2)
            # A lower bound on the full unmarked term. The axis uses an upper price.
            return (L4[0] if k==4 else L6[0])+(Y+sum(y[1] for y in G[1:])-5*G[0][2])*(one/6)
        a=Y
        for i in range(1,6):
            if f[i]:a-=value(i,f,0)
            else:a+=cheap(G[i][0]+[L4[i]+value(i,f,2),L6[i]+value(i,f,1)])
        return (a+(sum(f)-1)*value(0,f,0))*(one/sum(f))
    return {m:calc(m) for m in range(k%2,64,2)}
def solve(x0,b0,z0,radius,margin,verbose=True):
    global n,k
    k=len(z0);n=3*k+1
    assert len(b0)==k
    x=variable(0,x0,radius)
    off=(pi-sum(b0))/k
    b=[variable(i+1,b0[i]+off,radius) for i in range(k)]
    z=[variable(i+1+k,z0[i],radius) for i in range(k)]
    e=[variable(i+1+2*k,Z,radius) for i in range(k)]
    layers=[costs(*geometry(i,x,b,z,e)) for i in range(k)]
    left=lambda m:((m>>2)&1)+2*((m>>5)&1)
    right=lambda m:((m>>4)&1)+2*((m>>3)&1)
    def check(marking):
        # Subtract a common amount from every active occurrence.
        a=layers[0][marking[0]]
        for i,m in enumerate(marking[1:],1):a+=layers[i][m]
        r=sum(m!=0 for m in marking)
        if r==0:return True
        return a.low(True)>r*margin/5
    lower=[{m:y.low()-int(m!=0)*margin/5 for m,y in B.items()} for B in layers]
    rest=[Z]*(k+1)
    for i in reversed(range(k)):rest[i]=(rest[i+1]+min(t.lower() for t in lower[i].values())).lower()
    stack=[([],Z)];counts=[0,0,0]
    while stack:
        word,sub=stack.pop()
        j=len(word)
        if sub+rest[j]>0:
            counts[0]+=1;continue
        if j==k:
            if right(word[-1])!=left(word[0]):continue
            if not any(word):continue
            counts[1]+=1
            if not check(word):
                counts[2]+=1
                if verbose and counts[2]<3:
                    s=sum(layers[i][m] for i,m in enumerate(word))
                    print('unresolved',word,s.low(True),s.v,'error',s.e)
            continue
        for m,v in lower[j].items():
            if j>0 and left(m)!=right(word[-1]):continue
            stack.append((word+[m],sub+v))
    if verbose:print('k',k,'radius',radius.str(6),'goal',margin.str(12),'pruned prefixes, closed checks, unresolved',counts)
    return counts[2]==0
def vals(s):return list(map(A,s.split()))
cases={
    5:(A('.967520'),[pi/5]*5,[A('.06610')]*5),
    6:(A('.894279'),vals('.52845 .486015 .526405 .486015 .52845 .58626'),[Z]*6),
    4:(A('1.25'),vals('.671438 .703755 .671666 1.094734'),vals('-.024230 .080026 -.024340 -.001122'))}
def centres():
    global n,k
    words={4:[18,6,0,0],5:[63]*5,6:[60]*4+[62]*2}
    # Score in units of 10^-12, lower bound on the best marking at each centre.
    bounds={4:1592434108,5:1581803264,6:1582071260}
    for k,(x0,b0,z0) in cases.items():
        n=3*k+1
        off=(pi-sum(b0))/k
        a=(2*x0/3).sqrt()
        b=[t+off for t in b0]
        z=z0
        d=[(1-a*a).sqrt()*t.cos() for t in b]
        R=[y+(a*a+y*y-w*w).sqrt() for y,w in zip(d,z)]
        for h in b:assert 0<h<pi/2
        for v,t in zip(R,z):
            assert 2<v*v+(a+t)**2<4 and 2<v*v+(a-t)**2<4
        assert 2<4*a*a<4
        for i in range(k):
            for j in range(i+1,k):
                angle=sum(b[i:j])+sum(b[i+1:j+1])
                assert R[i]**2+R[j]**2-2*R[i]*R[j]*angle.cos()+(z[i]-z[j])*(z[i]-z[j])>2
        m=words[k]
        for i,h in enumerate(m):
            assert h%2==k%2
            assert (h>>2&1)==(m[i-1]>>4&1)
            assert (h>>5&1)==(m[i-1]>>3&1)
        total=Z
        for i,h in enumerate(m):
            L,t,Y=geometry(i,J(x0),list(map(J,b)),list(map(J,z)),[J(0)]*k)
            assert k!=5 or h==63
            y=costs(L,t,Y,True)[h]
            total+=y.v
        value=total*5/sum(t!=0 for t in m)
        q=bounds[k]
        assert q<value*10**12<q+1
        print('centre',k,'word',m,'normalized score',value.str(19))
        assert solve(x0,b0,z0,Z,A(q)/10**12)
def run():
    centres()
    for k,p in cases.items():
        assert solve(*p,A({5:300,6:500,4:100}[k])/10**6,A('.0001'))
if __name__=='__main__':run()
