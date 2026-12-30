"""Bounds at the two tetrahedra next to the small-gap member by closed squared-length boxes."""
from pathlib import Path
import os,sys
here=Path(__file__).resolve().parent
lib=here.parent.parent/'stage1'
os.chdir(lib)
sys.path.insert(0,str(lib))
import patches as p
from patches import A,J,Z,pi
os.chdir(here)
p.n=6
p.k=6
u=1/A(2).sqrt()
def geometry(t):
    M=A(1);D=A(0)
    for i in range(8):
        r=(2-(M-D)**2).sqrt()
        s=u+(1-D**2).sqrt()
        H=(2-(s-r)**2-s*s*t*t).sqrt()
        M=1/H;D=H-u
    R=A('.72')*t
    l=A('2.01')*R;e=A('4.01')*R
    near=2+A('4.01')*R
    other=2+A('16.1')*R
    assert 2+4*u*D>4-4*R*R
    assert 2*R<(e/2).sin()
    assert 1-(2-5*R*R)/(2*(1+R)**2)<l.sin()
    assert (pi/2-l)*3+pi-e>2*pi
    assert 2+4*R+2*R**2<near
    assert 5*R*R+2*(1+R)**2*(1+(l+e).sin())<other
    print('gap',t.str(8),'axis excess upper',(M-u).str(8),'R',R.str(8),'near',near.str(10),'other',other.str(10))
    return [(A(2),4*M*M),(A(2),near),(4-4*R*R,A(4)),(A(2),other),(A(2),near),(A(2),near)]
edges=p.ends
def models(bounds):
    lens=[p.variable(j,(a+b)/2,(b-a)/2) for j,(a,b) in enumerate(bounds)]
    T=[x*A('.375') for x in lens]
    def q(i,j):
        if i==j:return J(Z)
        return lens[edges.index((i,j) if i<j else (j,i))]
    def inner(i,j):return (q(0,i)+q(0,j)-q(i,j))*A('.5')
    x,y,z=q(0,1),q(0,2),q(0,3)
    a,b,c=inner(2,3),inner(1,3),inner(1,2)
    det=x*y*z+2*a*b*c-x*a*a-y*b*b-z*c*c
    V=det.sqrt()*A('.5')
    def angle(w):
        i,j=edges[w];l,m=edges[w^1]
        L=lens[w]
        P=2*L*(q(i,l)+q(i,m)-q(l,m))-(L+q(i,l)-q(j,l))*(L+q(i,m)-q(j,m))
        return p.arc(4*(L*det).sqrt(),P)
    t=list(map(angle,range(6)))
    Y=(sum(t)-2*pi-V*(p.db/2))*p.om
    return T,t,Y
def price(T,t,Y,m):
    X=[8*(x-1) for x in T]
    H=[v*A('.5') for v in p.contrasts([X[i] for i in (2,5,4,3)])]
    a,b,c,d=[(m>>i)&1 for i in (2,5,4,3)]
    j=14+2*p.types[3-a-2*b][3-c-2*d]+((m>>1)&1)
    h=p.contrasts([a,b,c,d])
    feat=[J(1),X[0],X[1],5*t[0]-2*pi,5*t[1]-2*pi,3*Y]+[w*s for s,w in zip(h,H)]
    feat+=[X[0]*X[0],X[1]*X[1],X[0]*X[1]]+[w*w for w in H]
    assert len(p.P[j])==len(feat)==15
    return -sum(w*v for v,w in zip(p.P[j],feat))-A('.8')*(t[0]-pi/3)
def run(tau):
    bounds=geometry(A(tau))
    M=u+A(1)/2000000
    assert bounds[0][1]<4*M*M
    assert 3*M*M/2<A('.750002')
    assert (1/(1-M*M).sqrt()).atan()<A('.956')
    assert A('.017687')*A('.000002')*40*pi<A('.00001')
    assert bounds[2][0]*3/8>A('1.49')
    assert all(v[1]*3/8<A('.7544') for j,v in enumerate(bounds) if j!=2)
    assert 7*A('.0044')*pi<A('.10')
    T,t,Y=models(bounds)
    print('Y lower',Y.low().str(10),'gap',t[0].low().str(10),(-(-t[0]).low()).str(10))
    assert Y.low()>A('2.31') and t[2].low()>pi/3
    assert t[0].low()>A('.95') and (-t[0]).low()>-A('.959')
    assert 2*pi-A('.001')-2*A('.959')-4*A('.956')>A('.54')
    assert 2*pi<2*A('.95532')+3*A('1.45752')
    # Inactive neighbour. Apply the same correction in its angle.
    assert (Y.low()-5*A('.10')-5*A('.00001'))/6+A('.28')*(t[0].low()-A('.95532'))>A('.222')
    for m in (2,8,10,16,18,24,26):
        v=price(T,t,Y,m)
        key=((m>>4)&1)+2*((m>>3)&1)
        b=A([222000,197740,199260,360000][key])/1000000
        w=v+A('.28')*(t[0]-A('.95532'))
        assert v.low()>b and w.low()>b
        print('mask',m,'lower',v.low().str(12),'with .28',w.low().str(12))
if __name__=='__main__':run('.001')
