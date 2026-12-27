"""Integer contraction, without interpolation. Symmetric test vectors and projectors computed from incidence."""
import json,itertools
from pathlib import Path
assert __debug__
base=Path(__file__).resolve().parent
from fractions import Fraction as F
import numpy as np
def check(n):
    table=json.load(open(base/f'pat/patterns_n{n}.json'))
    codes=[p.count(2)+4*p.count(3) for p in table['pats6']]
    assert len(set(codes))==7
    i,j=np.triu_indices(n,1)
    # Matrices M[p] indexed by the last two edges. Build by adding one edge
    # to their multigraph. A vertex of degree 0, 1, 2 adds 0, 1, 3 to its code.
    z=(i[:,None]==i).astype(np.int16)+(i[:,None]==j)+(j[:,None]==i)+(j[:,None]==j)
    def inc(v):
        a=((i==v)|(j==v)).astype(np.int16)
        h=a[:,None]+a
        return (h*h+h)//2
    a,b,c,d=map(inc,range(4))
    # E = (01)+(23)-(02)-(13). L = star difference 0 minus 1.
    def indicator(t,k):return (t==k).astype(np.int64)
    ME=np.stack([indicator(z+a+b,k)+indicator(z+c+d,k)-indicator(z+a+c,k)-indicator(z+b+d,k) for k in codes])
    mul=[n-4+z-(a==0)-(b==0),4-2*z-(a==1)-(b==1),z-(a==3)-(b==3)]
    ML=np.stack([sum(t*(indicator(z+a+h,k)-indicator(z+b+h,k)) for t,h in zip(mul,(0,1,3))) for k in codes])
    # A permutation-invariant slot contraction is scalar on E, L. For each
    # remaining slot, quadratic products are I, incidence Gram, or all-ones.
    def reduce_edges(X):
        return np.stack([X[:,(i==v)|(j==v),:].sum(axis=1) for v in range(n)],axis=1)
    def dot(X):
        v=X.reshape(7,-1)
        # Bounds cover all partial products, including cancellations
        assert (int(abs(v).max())**2)*v.shape[1]<2**63
        return (v@v.T).astype(object)
    P=[1,F(-1,n-2),F(4,n*(n-2))-F(2,n*(n-1))]
    L=[0,-P[1],F(-4,n*(n-2))]
    for M,kk,scale in [(ME,[0,1,2],4),(ML,[3],2*(n-2))]:
        assert np.all(M.sum(axis=0)==0)
        A=reduce_edges(M)
        B=M.sum(axis=1,keepdims=True)
        x,y,w=dot(M),dot(A),dot(B)
        u,v,h=dot(reduce_edges(A.transpose(0,2,1))),dot(A.sum(axis=2)),dot(B.sum(axis=2))
        T=[[x,y,w],[y,u,v],[w,v,h]]
        for k in kk:
            pair=[(P,P),(P,L),(L,L),(L,L)][k]
            G=sum(pair[0][r]*pair[1][s]*T[r][s] for r,s in itertools.product(range(3),repeat=2))
            assert all(F(p,36*scale)==F(q) for p,q in zip(G.flat,itertools.chain(*table['cub'][k]))),(n,k)
            if k==0:assert any(p!=0 and F(p,36*scale+1)!=F(q) for p,q in zip(G.flat,itertools.chain(*table['cub'][k])))
    print(n,'196 exact, altered scale detected',flush=True)
for n in range(6,41):check(n)
