"""Subsets of corners sufficient for the strict tangent-space sign."""
import sympy as s
from r3verify import *
J=s.Matrix([[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]])
def basis(A):
    B=A.nullspace()
    return s.Matrix.hstack(*B) if B else s.zeros(A.cols,0)
def works(V):
    R=-V.T*J*V
    return all(R[:k,:k].det()>0 for k in range(1,R.rows+1))
def test(name):
    r,C,P,Q,d,c,_=read(name)
    A=s.Matrix([1,0,0,1])
    # additional derivative of the price
    for t,(i,j) in zip(c,mm(d)):
        if i:
            A[0]+=t*i*(int(j==0)-1)
            A[2]+=t*i*(int(i==1)-1)
        if j:
            A[1]+=t*j*(int(j==1)-1)
            A[3]+=t*j*(int(i==0)-1)
    B=s.Matrix([2,0,0,2])-A
    L=s.Matrix([[-1,0,1,0,0,0],[0,-1,0,1,0,0],[0,0,-1,0,1,0],[0,0,0,-1,0,1]])
    normals=[L.T*A,-L.T*B]
    assert all(g.is_rational is True for g in A)
    signs='PQ'
    corners=[signs[j]+str(i) for j,T in enumerate([P,Q]) for i,h in enumerate(contacts(C,T)) if len(h)==2]
    def score(sub):
        equations=[]
        for j,G in enumerate(normals):
            R=[]
            for i in range(3):
                M=s.zeros(2,6);M[0,2*i]=1;M[1,2*i+1]=1
                R.append(M if signs[j]+str(i) in sub else G[2*i:2*i+2,:].T*M)
            I=L*basis(s.Matrix.vstack(*R))
            equations.append(basis(I.T).T)
        return works(basis(equations[0].col_join(equations[1])))
    assert score(tuple(corners))
    for k in range(len(corners)+1):
        F0=[z for z in combinations(corners,k) if score(z)]
        if F0:
            print(name.stem,'available',corners,'min',k,F0,flush=True);return
if __name__=='__main__':
    for g in ['poly3','hard3','sym3']:
        for name in sorted(Path(g).glob('*.json')):
            if name.stem!='r14':test(name)
