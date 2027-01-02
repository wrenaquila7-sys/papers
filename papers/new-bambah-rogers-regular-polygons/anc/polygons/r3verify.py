"""Verify stored polygon certificates with exact integer and rational arithmetic.
No optimisation libraries are imported.  --jets adds SymPy local tests.
"""
from r3geom import *
from r3poly import *
from pathlib import Path
import json
import sys
def read(name):
    record=json.loads(Path(name).read_text())
    C,P,Q=[canonical(record[k]) for k in ['C','P','Q']]
    d=record['d']
    c=[F(z) for z in record['coeff']]
    assert d>=3 and d%2==1 and len(c)==len(mm(d))
    check(C,P,Q)
    D,U,V=normalize(C,P,Q)
    assert vec(U)==(1,0,0,1) and vec(V)==(-1,0,0,-1)
    return record,D,U,V,d,c,area(P)
def f_value(T,d,c):
    x,y,u,v=T
    return x*v-y*u+sum(z*(x**i*y**j+u**i*v**j-(x+u)**i*(y+v)**j) for z,(i,j) in zip(c,mm(d)))
def verify(name):
    record,D,U,V,d,c,_=read(name)
    anchors=set(images(U,V))
    for x in anchors:
        assert f_value(x,d,c)==x[0]*x[3]-x[1]*x[2]
    w=prepare(d,c);a,ix,weights=data(d)
    vertices=[ix[tuple(d*int(l==j) for l in range(5))] for j in range(5)]
    N=H=K=L=0
    for S in top(D,U,V):
        b,z=exact(S,d,w)
        assert len(b)==len(a) and z>0
        for t,k in zip(S,vertices):
            assert (abs(b[k])==z)==(t in anchors)
        # Compare the homogeneous power expansion with an exact asymmetric evaluation.
        # This is diagnostic only, the coefficient expansion is the actual proof.
        ev=tuple(sum((i+1)*x for i,x in enumerate(row))/15 for row in zip(*S))
        rhs=sum(wt*p*prod((j+1)**e for j,e in enumerate(q)) for p,wt,q in zip(b,weights,a))
        assert rhs==f_value(ev,d,c)*z*15**d
        n,h,k=exact_tree(b,z,d)
        N+=n;H=max(H,h);K+=k;L+=1
    assert [N,H,K,L]==[record[x] for x in ('nodes','depth','leaves','simplices')]
    return N,H,K,L

def jets(name):
    import sympy as s
    r,C,P,Q,d,c,_=read(name)
    def restrict(H,V):
        T=-(V.T*H*V)
        return all(T[:i,:i].det()>0 for i in range(1,T.rows+1))
    def coeff(T):
        contacts0=contacts(C,T);N=sides(C)
        rows=[]
        for i,S in enumerate(contacts0):
            for j in S:
                vec=[0]*6;vec[2*i:2*i+2]=list(N[j][0])
                rows.append(vec)
        return s.Matrix(rows)
    def side(T):
        rows=coeff(T)
        x,y,u,v=s.symbols('x y u v')
        X=[x,y,u,v]
        point=dict(zip(X,vec(T)))
        F0=f_value(X,d,c)
        H=s.hessian(F0,X).subs(point)
        g=s.Matrix([s.diff(F0,t).subs(point) for t in X])
        L=s.Matrix([[-1,0,1,0,0,0],[0,-1,0,1,0,0],[0,0,-1,0,1,0],[0,0,0,-1,0,1]])
        z=L.T*g
        if g.is_zero_matrix:
            # A zero gradient needs a full-space negative Hessian.
            assert rows.rows<=2
            assert restrict(H,s.eye(4))
            return True,False,rows,g
        assert g.dot(s.Matrix(vec(T)))>0
        # All inward slacks must enter with strictly negative signs
        sol=list(s.linsolve((rows.T,-z)))[0]
        assert all(p>0 for p in sol)
        W=s.Matrix.hstack(*(L*q for q in rows.nullspace())) if rows.nullspace() else s.zeros(4,0)
        assert W.rank()==W.cols
        G=s.Matrix.hstack(*g.T.nullspace())
        return restrict(H,W),restrict(H,G),rows,g
    a,b,U,j=side(P);o,p,V,k=side(Q)
    assert j-k==s.Matrix([2,0,0,2])
    delta=4*(j[0]*j[3]-j[1]*j[2])-(j[0]+j[3])**2
    if j.is_zero_matrix:
        # Interior P and a sharp corner Q for the recombination theorem.
        assert U.rows==2 and (U*s.Matrix([[1,0],[0,1]]*3)).rank()==2
        for i,x in enumerate(Q):
            assert x in C
            w=sub(Q[(i+1)%3],Q[i-1])
            assert all(det(sub(y,x),w)<0 for y in C if y!=x)
        mode='CHORD'
    else:mode='PLANE' if delta>0 else 'VERTEX'
    assert a and o
    TT=s.Matrix([[1,0],[0,1]]*3)
    W=U.row_join(s.zeros(U.rows,2)).col_join((-V).row_join(V*TT))
    assert W.rank()==W.rows
    return U.rows,V.rows,W.rank(),int(a and o),int(b and p),mode
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions are required')
    names=[Path(x) for x in sys.argv[1:] if not x.startswith('--')] or sorted(Path('poly3').glob('*.json'))
    totals=[0,0,0,0]
    for name in names:
        record,D,U,V,d,c,a=read(name)
        out=[name.stem,'n',len(D),'d',d,'2M',a]
        if '--local' not in sys.argv:
            n,h,k,l=verify(name)
            out+=['EXACT simplex',l,'nodes',n,'depth',h,'contact-leaves',k]
            totals=[totals[0]+l,totals[1]+n,max(totals[2],h),totals[3]+k]
        if '--jets' in sys.argv:
            out+=['jets',*jets(name)]
        print(*out,flush=True)
    print('total',len(names),*totals)
