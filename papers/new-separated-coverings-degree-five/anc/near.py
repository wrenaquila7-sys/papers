"""Near-BCC check using the rounded data file and exact central weights.
Second-order Taylor arithmetic with Arb balls."""
from flint import arb as B,ctx
from pathlib import Path
import sys
ctx.prec=125
pi=B.pi()
db=5*B(5).sqrt()*pi/24
mu=db*(B(5)/12+25/(4*pi)*(1-2/B(3).sqrt()))
assert mu>0 and 3*db/(2*mu)>B('13.5')
O=B(27).sqrt()/(4*mu)
D0=db/mu
rows=[list(map(int,s.split())) for s in Path(sys.argv[1]).read_text().splitlines()]
assert len(rows)==39 and all(len(r)==9 for r in rows)
assert [r[0] for r in rows[12:15]]==[8875,9000,9125]
assert [r[0] for r in rows[25:28]]==[11750,12000,12250]
assert sum(rows[26][2:5])==304853
assert sum(rows[25][2:5])+sum(rows[27][2:5])==2*304853
assert all(row[i]==0 for row in rows[12:15] for i in (3,4,6))
assert all(row[6]==0 for row in rows[25:28])
assert min(row[5] for row in rows[25:28])>30000
assert min(row[7] for row in rows[25:28])>1000000
assert max(row[1] for row in rows[25:28])<-10000
assert max(row[1] for row in rows[12:15])<-10000
assert max(row[2] for row in rows[12:15])<-10000
assert max(row[5] for row in rows[12:15])<-20000
h4=B(304853)/10**6
m4=40*(h4-B(sum(rows[25][2:5]))/10**6)
h6=B('.75').sqrt()*h4+48*B(2).sqrt()/25*B('.9').sqrt()*B('.15')
m6=40*B('.228049')
N=6
rng=range(N)
pairs=[(i,j) for i in rng for j in range(i+1)]
def idx(i,j):return i*(i+1)//2+j if j<=i else idx(j,i)
class J:
    def __init__(self,v,g=None,h=None):
        self.v=B(v)
        self.g=[B(0)]*N if g is None else g
        self.h=[B(0)]*len(pairs) if h is None else h
    def __add__(x,y):
        if not isinstance(y,J):return J(x.v+y,x.g,x.h)
        return J(x.v+y.v,[a+b for a,b in zip(x.g,y.g)],[a+b for a,b in zip(x.h,y.h)])
    __radd__=__add__
    def __neg__(x):return x*(-1)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return y+(-x)
    def __mul__(x,y):
        if not isinstance(y,J):return J(x.v*y,[a*y for a in x.g],[a*y for a in x.h])
        return J(x.v*y.v,[x.v*b+y.v*a for a,b in zip(x.g,y.g)],
            [x.v*y.h[k]+y.v*x.h[k]+x.g[i]*y.g[j]+x.g[j]*y.g[i] for k,(i,j) in enumerate(pairs)])
    __rmul__=__mul__
    def unary(x,q,g,h):
        return J(q,[g*a for a in x.g],[g*x.h[k]+h*x.g[i]*x.g[j] for k,(i,j) in enumerate(pairs)])
    def root(x):
        q=x.v.sqrt()
        return x.unary(q,1/(2*q),-1/(4*q*x.v))
    def inv(x):return x.unary(1/x.v,-1/x.v**2,2/x.v**3)
    def atan(x):
        v=x.v;d=1+v*v
        return x.unary(v.atan(),1/d,-2*v/d**2)
def verify(e,quiet=False):
    # A, w, p, q, r and delta.
    X=[J(B(0,e),[B(int(i==j)) for j in rng]) for i in rng]
    A,w,p,q,r,s=X
    A=A+B('.6')
    b=(3-3*s-A)*B('.5')
    a=[A,b-w,b+w]; c=[p,q,r]
    D=A*(b*b-w*w-p*p)-(b-w)*q*q-(b+w)*r*r+2*p*q*r
    F=-D.root()*D0-J(2*pi*O)
    for i in range(3):
        j=(i+1)%3;k=(i+2)%3
        for sig in [1,-1]:
            T=(a[j]+a[k])*B('.5')+sig*c[i]
            P=a[i]*(a[j]+a[k])-a[j]*a[k]+c[i]*c[i]-c[j]*c[j]-c[k]*c[k]+2*sig*(a[i]*c[i]-c[j]*c[k])
            theta=J(pi/2)-(P*(8*D*T).root().inv()).atan()
            F+=theta*O
            if i==0:
                x=T-B('1.2');v=theta-pi/2
                assert abs(x.v)<B('.001') and abs(v.v)<B('.002')
                price=(x*m4+h4)*v
                # At these T, the other angles use strict lower bounds
                assert price.v<B('.002')
                assert theta.v-2*pi/5>B('.31')
                assert theta.v-pi/3>B('.52')
                assert 2*pi/3-theta.v>B('.52')
            else:
                x=T-B('.9');v=theta-pi/3
                assert abs(x.v)<B('.001') and abs(v.v)<B('.002')
                price=(x*m6+h6)*v
                assert price.v<B('.002')
                assert pi/2-theta.v>B('.52')
                assert 2*pi/3-theta.v>1
                assert 2*pi/5-theta.v>B('.2')
            F+=price
    dv=F.g[-1].lower()
    assert dv>12
    hess=[]
    for i in range(5):
        hess.append([F.h[idx(i,j)]/2 for j in range(5)])
    # Contribution of the sphere constraint to the half Hessian.
    for i in range(2,5):
        hess[i][i]+=dv/(3*(B('.6')+3*e if i==2 else B('1.2')+5*e))
    # Strict diagonal dominance.
    margins=[hess[i][i]-sum(abs(hess[i][j]) for j in range(5) if j!=i) for i in range(5)]
    if not quiet:
        print('e',e.str(9),'derivative',F.g[-1].str(8))
        for row in hess:print(' '.join(x.str(5) for x in row))
        print('row gaps',' '.join(x.lower().str(7) for x in margins))
    return all(x>0 for x in margins)
if __name__=='__main__':assert verify(B('.0001'))
