"""Check all contact jets in a continuous parameter on every interval."""
from interval4 import *
def jet(t):
    d,c=(next(i for i in range(3,20,2) if len(mm(i))==len(coeff(t))),coeff(t))
    def derivative(x,y,p,q):
        return sum(a*comb(i,p)*comb(j,q)*factorial(p)*factorial(q)*x**(i-p)*y**(j-q) for (i,j),a in zip(mm(d),c) if p<=i and q<=j)
    E=sy.Matrix([[1,0,0,0],[0,1,0,0]])
    R=sy.Matrix([[0,0,1,0],[0,0,0,1]])
    L=sy.zeros(4,1);H=sy.zeros(4)
    for u,v,A in [(1,0,E),(0,1,R),(-1,-1,-E-R)]:
        L+=A.T*sy.Matrix([derivative(u,v,1,0),derivative(u,v,0,1)])
        h=derivative(u,v,1,1)
        H+=A.T*sy.Matrix([[derivative(u,v,2,0),h],[h,derivative(u,v,0,2)]])*A
    return L,H
def prove(a,b):
    z=sy.Symbol('z')
    t=a+(b-a)*z
    def check(p,depth=0):
        f=sy.Poly(p,z);n=f.degree()
        assert p!=0 and f.nth(0)>0 and depth<12
        if all(sum(f.nth(i)*comb(k,i)/comb(n,i) for i in range(k+1))>0 for k in range(n+1)):return depth
        return max(check(p.subs(z,(z+i)/2),depth+1) for i in range(2))
    (g,j),(h,k)=jet(a),jet(b)
    L=g*(1-z)+h*z;U=j*(1-z)+k*z
    G=sy.Matrix([1,0,0,1]);D=sy.Matrix([[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]])
    tests=[]
    for s in (1,-1):
        n=G+s*L;T=D+s*U
        tests.append(check((n.T*D*n)[0]*2-(n.T*G)[0]**2))
        # One tangent displacement at each contact, normalised in the P basis.
        P=sy.Matrix([[1,0],[0,1],[-1,-1]])
        V=sy.Matrix.hstack((P.row(1)-P.row(0)).T,(P.row(2)-P.row(1)).T).inv()
        W=[]
        for i in range(3):
            w=V*(P.row(i-1)-P.row(i-2)+s*t*P.row(i)).T
            v=[sy.zeros(2,1)]*3;v[i]=w
            W.append((v[1]-v[0]).col_join(v[2]-v[1]))
        A=sy.Matrix.hstack(*W)
        assert (n.T*A).applyfunc(sy.expand)==sy.zeros(1,3)
        Y=-A.T*T*A
        tests.extend(check(Y[:i,:i].det()) for i in (1,2,3))
    print('jets',a,b,'depth',max(tests),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    knots=list(map(F,sys.argv[1:]))
    for a,b in zip(knots,knots[1:]):prove(a,b)
