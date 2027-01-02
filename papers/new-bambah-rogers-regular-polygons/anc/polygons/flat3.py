"""Additional checks for the local theorem with one flat apex on each side."""
from r3verify import *
def extra(name):
    rec,C,P,Q,d,c,_=read(name)
    if rec['name']=='r14':return
    x,y,u,v=s.symbols('x y u v')
    X=[x,y,u,v]
    g=[s.diff(f_value(X,d,c),t) for t in X]
    def forms(T):
        a,b,h,k=[F(z.subs(dict(zip(X,vec(T))))) for z in g]
        f=(-a,-b),(a-h,b-k),(h,k)
        assert all(det(f[i],f[(i+1)%3])>0 for i in range(3))
        return f
    A= forms(P);B=forms(Q)
    ids=[i for i in range(3) if len(contacts(C,P)[i])==len(contacts(C,Q)[i])==1 and det(A[i],B[i])]
    assert ids
    for i in ids:
        p,q=A[i],B[i]
        e=edges(P)[(i+1)%3]
        assert add(p,neg(q))==mul(2,(-e[1],e[0]))
        for Y in [A,B]:
            assert add(Y[0],Y[1])==neg(Y[2])
    print(name.stem,'apex labels',ids)
if __name__=='__main__':
    import sympy as s
    for name in sorted(Path('poly3').glob('*.json')):extra(name)
