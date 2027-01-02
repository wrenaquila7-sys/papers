"""Exact derivative tests of the wall price."""
from wall4 import price,a,b,F,mm,comb,sy
def jet(x,y,u,v,sgn,co):
    def f(x,y):
        return sum(z*x**i*y**j for z,(i,j) in zip(co,mm(11)))
    w=sy.symbols('W:4')
    x,y,u,v=[p+t for p,t in zip((x,y,u,v),w)]
    e=x*v-y*u+sgn*(f(x,y)+f(u,v)-f(x+u,y+v))
    box=dict.fromkeys(w,0)
    L=sy.Matrix([e.diff(t).subs(box) for t in w])
    H=sy.hessian(e,w).subs(box)
    return L.applyfunc(sy.expand),H.applyfunc(sy.expand)
def run():
    z=sy.Symbol('z')
    A=sy.Rational(a);B=sy.Rational(b)
    t=A+(B-A)*z
    tau=2*sy.sqrt(3)-3
    co=price(t)[1]
    g=sy.Matrix([1,0,0,1]);G=sy.Matrix([[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]])
    def check(x):
        p=sy.Poly(x,z);n=p.degree()
        assert all(sum(p.nth(i)*comb(k,i)/comb(n,i) for i in range(k+1))>0 for k in range(n+1))
    for s in (1,-1):
        n,H=jet(1,0,0,1,s,co)
        assert (n-g-s*t*sy.Matrix([-1,2,-2,1])/3).applyfunc(sy.expand)==sy.zeros(4,1)
        check(2*(n.T*G*n)[0]-(n.T*g)[0]**2)
        # ker n, using nonvanishing n[0]
        check(n[0])
        V=sy.eye(4)[:,1:]*n[0]-sy.eye(4)[:,0]*n[1:,:].T
        M=-V.T*H*V
        for i in range(1,4):check(M[:i,:i].det())
    print('P and Q over interval verified')
    r=sy.sqrt(3)/3
    l,H=jet(2*r,r,-r,r,-1,[x.subs(z,(tau-A)/(B-A)).simplify() for x in co])
    assert l==sy.zeros(4,1)
    for i in range(1,5):assert (-H[:i,:i]).det().simplify()>0
    print('reflected copy of R at tau verified')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
