"""Exact finite-grid upper bounds. Floating LP search, rational checks."""
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from math import lcm
from collections import Counter
from itertools import permutations,product,combinations_with_replacement
import warnings,sys
warnings.filterwarnings("ignore",message="Unrecognized options")
def det(p,q):return p[0]*q[1]-p[1]*q[0]
def width(p):return max(abs(p[0]),abs(p[1]),abs(p[1]-p[0]))
def neg(p):return (-p[0],-p[1])
def rat(v):
    a=[F(float(t)).limit_denominator(100000) for t in v]
    b=lcm(*(t.denominator for t in a))
    return np.array([int(t*b) for t in a],dtype=object),b
def test(N=3,k=1,weak=0):
    G={p for p in product(range(-2*N+1-weak,2*N+weak),repeat=2)
       if (p[0]*k-p[1])%N==0 and width(p)<2*N+weak}
    W=[]
    for x,y in combinations_with_replacement(sorted(G),2):
        z=neg((x[0]+y[0],x[1]+y[1]))
        if z in G and z>=y and abs(det(x,y))<3*N*N:W.append((x,y,z))
    n=len(W)
    c=np.array([abs(det(x,y))-N*N for x,y,z in W])
    V=sorted(p for p in G if p>neg(p))
    B=np.array([[t.count(p)-t.count(neg(p)) for p in V] for t in W])
    J=[W.index(tuple(sorted(neg(x) for x in p))) for p in W]
    P=np.array([N,0,0,N]); R=np.array([1,0,0,1])
    fixed=tuple(i for i,t in enumerate(W) if set(t)=={(N,0),(0,N),(-N,-N)})
    assert len(fixed)==1
    fixed=fixed+(J[fixed[0]],)
    # indexed support inequalities n.(Y-P)<=0 and n.(Y+P)<=tr(Y+P)
    rows=[]; types=[]
    for i,t in enumerate(W):
        for x,y,z in permutations(t):
            d=det(x,y)
            if not d:continue   # unnecessary
            X=np.array(x+y)*int(np.sign(d))
            for a,b in [(X-P,0),(X+P,(X+P)@R)]:
                if a.any():
                    rows.append(list(a)+[b]);types.append(i)
    rows=np.array(rows);types=np.array(types)
    opts={'threads':1}
    counts=Counter()
    print('start',N,k,weak,len(G),n,'high',sum(c>0),flush=True)
    def certificate(ids):
        rowid=np.where(np.isin(types,ids+fixed))[0]
        A=rows[rowid]
        res=linprog(A[:,4],A_eq=np.vstack([A[:,:4].T,np.ones(len(A))]),b_eq=[0,0,0,0,1],options=opts)
        if not res.success or res.fun>-1e-7:return None
        x,b=rat(res.x)
        z=x@A.astype(object)
        assert min(x)>=0 and not any(z[:4]) and z[4]<0
        return sorted(set(types[rowid[x>0]])-set(fixed))
    banpairs=[(i,j) for i in range(n) for j in range(i) if
              (i==J[j] and c[i]>0) or (c[i]+c[j]>=N*N and any(neg(x) in W[j] for x in W[i]))]
    clash={i:set() for i in range(n)}
    for i,j in banpairs:
        clash[i].add(j);clash[j].add(i)
    visited=set()
    def prove(ids):
        key=sum(1<<int(i) for i in ids)
        if key in visited:return
        visited.add(key)
        if len(visited)%5000==0:print('cases',len(visited),counts,flush=True)
        if len(visited)>20000:raise RuntimeError('budget')
        L=list(ids)
        A=B[L,:];h=c[L]
        res=linprog(-h,A_eq=np.vstack([A.T,np.ones(len(A))]),b_eq=[0]*len(V)+[1],options=opts)
        assert res.success
        if res.fun>-1e-7:
            # Dual multipliers give nonnegative slacks in every orientation
            v,b=rat(-res.eqlin.marginals[:-1])
            assert min(A.astype(object)@v-h.astype(object)*b)>=0
            counts['leaf']+=1
            return
        supp=tuple(i for i,x in zip(L,res.x) if x>1e-7)
        pair=next(((i,j) for i,j in banpairs if i in supp and j in supp),None)
        if pair:
            counts['opposite']+=1
            j=max((i for i in supp if clash[i].intersection(supp)),key=lambda i:len(clash[i].intersection(ids)))
            prove(ids-{j})
            prove(ids-clash[j])
            return
        else:
            ban=certificate(supp)
            if ban is None:
                print('UNCERTIFIED',res.fun,supp,flush=True)
                for i in supp:print(W[i],c[i],res.x[L.index(i)])
                raise RuntimeError
            counts['Farkas'+str(len(ban))]+=1
        for i in sorted(ban,key=lambda i:-len(clash[i])):
            prove(ids-{i})
            ids=ids-clash[i]
    prove(frozenset(range(n)))
    print('SUCCESS',len(visited),counts,flush=True)
if __name__=='__main__':test(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (3,2,0)))
