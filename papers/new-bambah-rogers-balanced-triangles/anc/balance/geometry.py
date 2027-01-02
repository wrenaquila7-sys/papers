"""Exact sign tests for Section 6 on the entire interval 0 < d <= 10^-32,
where d is the parameter delta of the paper.
Call with Python 3, assertions on. No external packages.
Polynomials use ascending rational coefficients. The probabilistic argument
which leads from these inequalities for vertices to the exact common maxima
is in the proof of Theorem 6.1.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

D0 = Q(1,10**32)
class Poly(tuple):
    def __new__(cls,*seq):
        while seq and not seq[-1]:
            seq = seq[:-1]
        return tuple.__new__(cls,seq)
    def __add__(self,y):
        if not isinstance(y,Poly): y=Poly(y)
        m=min(len(self),len(y))
        return Poly(*(tuple(self[j]+y[j] for j in range(m))+self[m:]+y[m:]))
    __radd__=__add__
    def __neg__(self):
        return Poly(*(-x for x in self))
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return -self+y
    def __mul__(self,y):
        if not isinstance(y,Poly): return Poly(*(y*x for x in self))
        v=[0]*(len(self)+len(y))
        for i,x in enumerate(self):
            if x:
                for j,z in enumerate(y):
                    if z: v[i+j]+=x*z
        return Poly(*v)
    __rmul__=__mul__
    def __pow__(self,k):
        return prod((self,)*k,start=Poly(1))
    def sign(self):
        if not self: return 0
        i=next(j for j,x in enumerate(self) if x)
        tail=sum(abs(x)*D0**j for j,x in enumerate(self[i+1:],1))
        assert abs(self[i])>tail, self
        return 1 if self[i]>0 else -1

d=Poly(0,1)
one=Poly(1)
b=((1,0),(0,1),(-1,-1))
def sub(p,q): return (p[0]-q[0], p[1]-q[1])
def add(p,q): return (p[0]+q[0], p[1]+q[1])
def mul(s,p): return (s*p[0],s*p[1])
def cross(p,q): return p[0]*q[1]-p[1]*q[0]
def area(p,q,r): return cross(sub(q,p),sub(r,p))*Q(1,3)
I=range(3)
signs=(1,-1)
t=tuple(sub(b[(i+1)%3],b[i-1]) for i in I)
eta=Q(1,32)
lam=Q(7,256)
old=((0,0,0),(0,1,1),(1,1,2),(2,2,2))
ex=((-1,-1,-1),)
N=10**22
K=2**16
def f(a,i,k,dense=False):
    if k==-1:
        assert not dense
        return -1-lam/3
    g=(1+2*min(1,k),-2*k,0)[i]
    U=Q(((0,5,12),(0,1,8),(0,1,4))[i][k],2)
    if dense:
        g+=Q(1,3)-(i==0)
        U+=Q(k,4096)
    return -U+a*eta*g
def heights(a,s,dense=False):
    return [f(a,i,k,dense) for i,k in enumerate(s)]
def atom(a,i,k,dense=False):
    rr=1+d**2*Q(3,2)*f(a,i,k,dense)
    return add(mul(rr,b[i]),mul(k*d,t[i]))
P=tuple(atom(1,i,-1) for i in I)
star=area(*P)
def endpoint(a,i,e):
    direction=sub(sub(P[(i+1)%3],P[i-1]),mul(d*Q(3*a,100),P[i]))
    return add(P[i],mul(e*d**4,direction))
def items(n,dense=False):
    # Body itself. For n=30 the k=-1 atoms are exactly segment endpoints.
    seq=[]
    for a,i in ((1,0),(-1,2),(1,1),(-1,0),(1,2),(-1,1)):
        if n==30:
            for e in (-1,1): seq.append(((a,i,-1,e),mul(a,endpoint(a,i,e))))
        if n==24: seq.append(((a,i,-1,0),mul(a,P[i])))
        for k in I: seq.append(((a,i,k,0),mul(a,atom(a,i,k,dense))))
    assert len(seq)==n
    return seq
def sides(seq):
    vs=[p for label,p in seq]
    return list(zip(vs,vs[1:]+vs[:1]))
def orient(u,v,p): return cross(sub(v,u),sub(p,u))
def strict_hull(seq):
    for i,(u,v) in enumerate(sides(seq)):
        for j,(_,p) in enumerate(seq):
            if j not in (i,(i+1)%len(seq)):
                assert orient(u,v,p).sign()==1, (i,j)
def fit(a,vs,seq,strict=True):
    for p in vs:
        for u,v in sides(seq):
            s=orient(u,v,mul(a,p)).sign()
            assert s>=int(strict),(p,u,v)
def ref18(a,s): return tuple(atom(a,i,k) for i,k in enumerate(s))
B=ref18(1,old[1])
best18=area(*B)
def check_atoms(n):
    seq=items(n)
    strict_hull(seq)
    gap=1-d**2*Q(3,8)
    top=1+d**2*Q(1,30)
    targets=old+(ex if n>18 else ())
    hit=set()
    cnt=[0,0,0]
    for (a,i,k,_),p in seq:
        for z in sub(mul(a,p),b[i]):
            assert (5*d+z).sign()>0 and (5*d-z).sign()>0
        for z in sub(mul(a,p),add(b[i],mul(d*k,t[i]))):
            assert (10*d**2+z).sign()>0 and (10*d**2-z).sign()>0
    # All permutations by checking both signs of the area.
    # Repeated indices have area zero.
    for trip in combinations(seq,3):
        labs,points=zip(*trip)
        A=area(*points)
        for idx in ((0,1,2),(0,2,1)):
            val=A if idx[1]==1 else -A
            a,i,*_=labs[idx[0]]
            if not all(labs[j][:2]==(a,(i+m)%3) for m,j in enumerate(idx)):
                assert (Q(3,4)-val).sign()>0
                cnt[0]+=1
                continue
            assert (top-val).sign()>0
            s=tuple(labs[idx[(j-i)%3]][2] for j in I)
            if s not in targets:
                assert (gap-val).sign()>=0, (s,val)
                cnt[1]+=1
                continue
            hit.add((a,s))
            cnt[2]+=1
            if s in old:
                if a==(-1,1,-1,1)[old.index(s)]:
                    assert (best18-val).sign()==int(s!=old[1])
                else:
                    assert (val-best18).sign()>0
            else:
                assert (star+100*d**4-val).sign()>0
    assert hit==set(product(signs,targets))
    print(n,'strict vertices, oriented triples (other labels, ordinary, special)',cnt)
def check_max():
    assert best18==1-Q(1,32)*d**2+Q(1,32)*d**3+Q(381,2048)*d**4
    assert star==(1-(3+lam)*Q(1,2)*d**2)**2+3*d**2
    assert (star-best18).sign()==1
    assert (best18-(1-eta*d**2)).sign()==1
    assert (1-Q(30,1000)*d**2-best18).sign()==1
    assert (1-Q(25,1000)*d**2-star).sign()==1
    for n in (18,24,30): check_atoms(n)
    fit(1,B,items(18),False)
    shift=mul(d**2,(-Q(1,16),Q(1,8)))
    fit(-1,[add(p,shift) for p in B],items(18))
    for a in signs:
        fit(a,P,items(30),False)
        fit(a,[atom(a,i,k) for i in I for k in I],items(30),False)
    for i in I:
        assert P[i]==mul(Q(1,2),add(endpoint(1,i,-1),endpoint(1,i,1)))
        assert P[i]==mul(Q(1,2),add(endpoint(-1,i,-1),endpoint(-1,i,1)))
    p=(Q(1,30)+eta)/(Q(3,8)+Q(1,30))
    assert p<Q(1,6)
    assert (1-p)**3>p and 6*p+1000*D0<1
    assert Q(3,8)-eta-3*p*(Q(1,30)+eta)>Q(1,4)
    assert 400*D0**2<Q(1,4)
    # local matrix and tilted supports
    assert (star-Q(9,10)).sign()==1
    assert 10**7*D0<Q(1,100)
    for z in sub(P[1],P[0])+sub(P[2],P[0]):
        assert (3-z).sign()==(3+z).sign()==1
    print('2M/3 (18), ascending',tuple(map(str,best18)))
    print('2M/3 (30), ascending',tuple(map(str,star)))
    print('control: using the all-zero node as M fails strictly',
          (best18-area(*ref18(-1,old[0]))).sign()==1)

# Tuple (sign, unnormalised units of 1/4096, original node, radial height).
def raw():
    for a in signs:
        for s in old: yield a,4096,s,sum(heights(a,s))-Q(1,256)
        yield a,1,(1,0,0),(-272 if a==1 else -16)
        yield a,1,(2,2,1),(-16 if a==1 else -272)
def level(r):
    l=256*(r+16)
    assert l==int(l) and abs(l)<=K
    return int(l)
def wp(i,r,x): return add(mul(1+Q(r,2)*d**2,b[i]),mul(d*x,t[i]))
def check_witness(dense=False):
    # Verify the full axis-aligned smear boxes and correction cube
    # directly against every side. For fixed r, the vertex map is affine.
    seq=items(18,dense)
    strict_hull(seq)
    h=Q(1,512)*d
    err=0
    for a,w,s,r in raw():
        ff=heights(a,s,dense)
        normals=[(3*y-sum(ff))/2 for y in ff]
        v=((4*normals[0]+2*normals[1])/3,(2*normals[0]+4*normals[1])/3)
        assert sum(normals)==0
        for i,k in enumerate(s):
            assert Q(cross(v,t[i]),2)==normals[i]
            for j in (N,2*N-1):
                x=k+(1 if k<2 else -1)*j*h
                fit(a,[add(wp(i,r,x),mul(d**2,v))],seq)
        x=[k+(N if k<2 else 1-2*N)*h for k in s]
        score=area(*(wp(i,r,x[i]) for i in I))
        assert score.sign()==1
        err+=w*(score-(1-d**2*Q(21,1000)))
    assert err.sign()==1
    assert K+2<N//2 and 2*N+K+2<3*N
    assert (3*N*h-Q(1,10)).sign()<0
    for a,r in product(signs,(-16,-16+Q(1,256))):
        v=(-2,0)
        for i,x in product(I,(N//2*h,2-N//2*h)):
            fit(a,[add(wp(i,r,x),mul(d**2,v))],seq)
    assert (1-16*d**2).sign()==1
    assert 8*(Q(25,1000)-Q(21,1000))>16*Q(1,10**9)
    assert all(-300<r<1 for a,w,s,r in raw())
    print('raw and added triangle boxes strictly fit',('dense' if dense else 'original'))
    # Control: the unperturbed hexagon has width 2 along (1,-1).
    a,w,s,r=list(raw())[1]
    pts=[wp(i,r,k+N*h) for i,k in enumerate(s)]
    dx,dy=sub(pts[0],pts[1])
    assert (dx-dy-2).sign()>0
    assert max(area(*p) for p in product(b+tuple(mul(-1,x) for x in b),repeat=3))==1
    print('control: smeared B fails width in limiting hexagon, 2M/3 there = 1')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    check_max()
    check_witness()
    check_witness(True)
