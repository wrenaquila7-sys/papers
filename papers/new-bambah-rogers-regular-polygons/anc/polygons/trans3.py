"""Extra hypotheses for the second-order bound and the theorem on two segments, all inputs."""
import sympy as s
from r3verify import *
import flat3
flat3.s=s
def check_all(name):
    r,C,P,Q,d,c,_=read(name)
    if r['name']=='r14':return
    for e in edges(P):
        assert all(abs(dot(n,e))<max(dot(n,x) for x in C)-h for n,h in sides(C))
    x,y,u,v=s.symbols('x y u v')
    X=[x,y,u,v]
    g=[s.diff(f_value(X,d,c),t) for t in X]
    def forms(T):
        a,b,h,k=[F(z.subs(dict(zip(X,vec(T))))) for z in g]
        return (-a,-b),(a-h,b-k),(h,k)
    A=forms(P);B=forms(Q)
    assert all(det(a,b)!=0 for a,b in zip(A,B))
    flat3.extra(name)
if __name__=='__main__':
    for dir in ['poly3','hard3','sym3']:
        for name in sorted(Path(dir).glob('*.json')):check_all(name)
    print('all transverse, except interior r14 which is omitted')
