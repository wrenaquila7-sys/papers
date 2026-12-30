"""Short-gap geometry and price bounds, with both auxiliary fans. Use assertions."""
from pathlib import Path
from flint import arb as A,ctx
ctx.prec=160
pi=A.pi()
K=10**9
u=1/A(2).sqrt()
def step(t):
    M=A(1);D=A(0)
    for i in range(7):
        r=(2-(M-D)**2).sqrt()
        s=u+(1-D**2).sqrt()
        H=(2-(s-r)**2-s*s*t*t).sqrt()
        M=1/H;D=H-u
    return M,D
def bounds(t,R,l,e,q):
    M,D=step(A(t))
    R,l,e,q=map(A,(R,l,e,q))
    assert 2+4*u*D>4-4*R*R
    assert 2*R<(e/2).sin()
    assert 1-(2-5*R*R)/(2*(1+R)**2)<l.sin()
    assert (pi/2-l)*3+pi-e>2*pi
    assert 2+4*R+2*R**2<q
    assert 5*R*R+2*(1+R)**2*(1+(l+e).sin())<q
    print('threshold',t,'axis at most',M.str(14),'abs height at least',D.str(14),
          'long spoke squared at least',(2+4*u*D).str(14),'other five squared below',q.str(8))
    return M,D
bounds('.02','.016','.033','.065','2.27')
M,D= bounds('.00001','.00003','.000061','.000121','2.0005')
M,D=bounds('.0000001','.0000003','.00000061','.00000121','2.000005')
assert M<u+A(1)/K and D>u-A(1)/K
assert 8*M*M/2<A('2.000000000001')
assert 2+4*u*D>A('3.9999999999997')
assert 2+4*u*D>4-A(3)/K
assert 3*M*M/2<A('.750000003')
assert (1/(1-M*M).sqrt()).atan()<A('.956')
assert A(1)/2+D/A(2).sqrt()>A('.0001').cos()
# A tetrahedron with one long spoke on the incoming face, edge 02.
def span(a,b):return A(a).union(A(b))
near=span(2,'2.000005')
far=span('3.9999999999997',4)
edges=[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
Q=[span(2,'2.000000000001'),near,far,near,near,near]
T=[3*v/8 for v in Q]
def dist(i,j):return Q[edges.index((i,j) if i<j else (j,i))]
def dihedral(k):
    i,j=edges[k];l,m=edges[k^1]
    a=Q[k].sqrt()
    # Distances along the axis from endpoint i.
    z=(dist(i,l)+Q[k]-dist(j,l))/(2*a)
    w=(dist(i,m)+Q[k]-dist(j,m))/(2*a)
    r=(dist(i,l)-z*z).sqrt()
    s=(dist(i,m)-w*w).sqrt()
    c=(dist(i,l)+dist(i,m)-dist(l,m)-2*z*w)/(2*r*s)
    t=c.acos()
    return t,a*r*s*t.sin()/2
pairs=list(map(dihedral,range(6)))
t=[v[0] for v in pairs]
V=pairs[0][1] # 3V
db=5*A(5).sqrt()*pi/24
mu=db*(A(5)/12+25/(4*pi)*(1-2/A(3).sqrt()))
Y=(sum(t)-2*pi-V*db/2)*A(27).sqrt()/(4*mu)
print('angles',[x.str(10) for x in t],'3V',V.str(10),'Y',Y.str(12))
assert Y>A('2.30') and A('.954')<t[0]<A('.957') and t[2]>pi/3
# G4 and G3 vanish on the long spoke, G6 and G7 nonnegative.
# Other weights use only the first segment.
assert (near*3/8-A('.75'))<A('.00019')
assert 7*A('.00019')*pi<A('.005')
assert (Y-5*A('.005')-5*A('.00001'))/6>A('.37')
assert 2*pi-2*A('.957')-A('.00001')-4*A('.956')>A('.54')
assert 2*pi-2*A('.957')-A('.00001')>A('4.36')
assert (1/A(2).sqrt())*4*A('.00018')>A('.0005')
assert 2*A('.00018')<A('.001')
def contrast(a,b,c,d):return [a-b+c-d,a+b-c-d,a-b-c+d]
X=[8*(v-1) for v in T]
H=[v/2 for v in contrast(*(X[i] for i in (2,5,4,3)))]
J=[[0,1,1,2],[1,3,4,5],[1,4,3,5],[2,5,5,6]]
root=Path(__file__).resolve().parent
for path in (root.parent.parent/'stage1'/'equal'/'safe6.dat',root.parent/'repair'/'opp2.dat'):
    table=[[A(int(i))/10**8 for i in row.split()] for row in path.read_text().splitlines()]
    for m in (2,8,10,16,18,24,26):
        a,b,c,d=[(m>>i)&1 for i in (2,5,4,3)]
        z=14+2*J[3-a-2*b][3-c-2*d]+((m>>1)&1)
        h=contrast(a,b,c,d)
        feat=[1,X[0],X[1],5*t[0]-2*pi,5*t[1]-2*pi,3*Y]+[s*w for s,w in zip(h,H)]
        feat+=[X[0]**2,X[1]**2,X[0]*X[1]]+[w*w for w in H]
        assert len(table[z])==len(feat)==15
        P=sum(v*w for v,w in zip(table[z],feat))+A('.8')*(t[0]-pi/3)
        print(path.name,'mask',m,'-P6',(-P).str(12))
        assert -P>A({2:'.224',8:'.2004',10:'.2004',16:'.1989',18:'.1989'}.get(m,'.36'))
    assert t[0]>A('.95528')
    assert 2*pi-2*A('.95528')-3*A('1.45752')<A('.0001')
