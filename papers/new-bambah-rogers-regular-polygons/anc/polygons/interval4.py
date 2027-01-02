"""Exact continuum test on C_t. Bernstein in t and in simplex weights.
Needs saved prices only. Interpolation uses Python integers and Fractions.
"""
from r3verify import *
from family4 import body
from math import comb,lcm
from functools import lru_cache
from time import perf_counter
import numpy as np
import sympy as sy
@lru_cache(None)
def coeff(t):
    if t==1:
        x,y=sy.symbols('x y')
        dx,dy=-x-y,x-2*y
        z=(dy/3,-dx/3,(dx-dy)/3)
        v=[z[j]-z[j-2] for j in range(3)]
        g=prod(1-p for p in v)**2-prod(1+p for p in v)**2
        pol=sy.Poly(6*(prod(v)/18+g/1000),x,y)
        return tuple(F(pol.nth(i,j)) for i,j in mm(5))
    rec,C,P,Q,d,c,m=read('poly4/t%d_%d.json'%(t.numerator,t.denominator))
    assert (C,P,Q)==normalize(*body(t))
    return tuple(c)
def score(a,b,t):
    l=coeff(a);r=coeff(b)
    n=max(len(l),len(r));d=next(i for i in range(3,20,2) if len(mm(i))==n)
    c=[((b-t)*x+(t-a)*y)/(b-a) for x,y in zip(l+(F(0),)*(n-len(l)),r+(F(0),)*(n-len(r)))]
    return d,c
@lru_cache(None)
def interp(n):
    # interior nodes (i+1)/(n+2)
    M=sy.Matrix([[comb(n,j)*(i+1)**j*(n+1-i)**(n-j) for j in range(n+1)] for i in range(n+1)])
    T=M.inv()*(n+2)**n
    h=lcm(*(int(x.q) for x in T))
    out=np.array([[int(z*h) for z in row] for row in T.tolist()],dtype=object)
    assert (out@np.array(M.tolist(),dtype=object)==h*(n+2)**n*np.eye(n+1,dtype=object)).all()
    return out,h
def cells(t):
    D,U,V=normalize(*body(t))
    return list(top(D,U,V))
def check(a,b):
    assert F(0)<a<b<=1 and __debug__
    start=perf_counter()
    d,_=score(a,b,a)
    n=2*d+1
    T,L=interp(n)
    # Data at interior nodes, shared simplices ordered by the facet construction.
    Z=[]
    for j in range(n+1):
        t=a+(b-a)*F(j+1,n+2)
        d0,c=score(a,b,t)
        assert d0==d
        S=cells(t)
        assert len(S)==132
        Z.append((S,prepare(d,c),(9-t*t)**d))
    # Each row is polynomial in t after multiplication by H^d.
    # Reconstruct homogeneous coefficients as integers; normalise each
    # new row by its own denominator Bernstein coefficient.
    print('start',a,b,d,n,flush=True)
    N=R=J=0
    _,U,W=normalize(*body(F(1,2)))
    anchors=set(images(U,W))
    vi=[data(d)[1][tuple(d*int(i==j) for i in range(5))] for j in range(5)]
    for i in range(132):
        bs=[];ds=[]
        for S,op,H in Z:
            x,e=exact(S[i],d,op)
            bs.append(x+[e]);ds.append(H/e)
        h=lcm(*(z.denominator for z in ds))
        scale=np.array([int(z*h) for z in ds],dtype=object)
        V=(T*scale)@np.array(bs,dtype=object)
        for j,idx in enumerate(vi):
            vertex=Z[0][0][i][j]
            if vertex in anchors:
                assert all(S[i][j]==vertex for S,op,H in Z)
            else:
                assert all(abs(int(V[k,idx]))<int(V[k,-1]) for k in [0,n])
        for k,p in enumerate(V):
            v=p.tolist()
            M=v.pop()
            assert M>0
            try:
                nodes,depth,hits=exact_tree(v,M,d)
            except ValueError as e:
                print('reject',a,b,'simplex',i,'slice',k,e,flush=True)
                return False
            N+=nodes;R=max(R,depth);J+=hits
    print('PASS',a,b,'d',d,'rows',132*(n+1),'nodes',N,'depth',R,'hits',J,'sec',round(perf_counter()-start,2),flush=True)
    return True
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    knots=list(map(F,sys.argv[1:]))
    for a,b in zip(knots,knots[1:]):
        if not check(a,b):raise RuntimeError((a,b))
