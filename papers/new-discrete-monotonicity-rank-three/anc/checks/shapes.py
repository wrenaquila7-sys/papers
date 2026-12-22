"""shapes.py: a second computation of the finite checks of Section 3 of the paper (Lemma 3.2, Lemma 3.5 and the two
sets of Remark 3.7), by other means than checks.py, see Appendix A.1."""
from itertools import product,combinations
from collections import Counter
from math import gcd

vecs=list(product(range(3),repeat=2))
stat=Counter()
for n in range(5,10):
    for S in combinations(vecs,n):
        M=[]
        for a,b in [(1,1),(1,0),(0,1),(1,-1)]:
            for t in range(3):
                L=[int((a*x+b*y-t)%3==0) for x,y in S]
                if sum(L)==3:M.append(L)
        m=len(M)
        piv=0
        for i in range(n):
            for j in range(piv,m):
                if not M[j][i]:continue
                M[j],M[piv]=M[piv],M[j]
                for z in range(piv+1,m):
                    M[z]=[(x*M[piv][i]-y*M[z][i])%3 for x,y in zip(M[z],M[piv])]
                piv+=1
                break
        stat[n,m,n-piv]+=1
print(sorted(stat.items()))
assert stat=={(5,1,4):72,(5,2,3):54,(6,2,4):12,(6,3,3):72,(7,5,3):36,(8,8,3):9,(9,12,3):1}
def det(a,b,c,d):
    x,y,z=[i-j for i,j in zip(a,d)]
    u,v,w=[i-j for i,j in zip(b,d)]
    p,q,r=[i-j for i,j in zip(c,d)]
    return x*(v*r-w*q)+y*(w*p-u*r)+z*(u*q-v*p)
def lattice(K,l):
    T=[tuple(l*x for x in v) for v in K]
    D=det(*T)
    assert D
    for p in product(*(range(min(s),max(s)+1) for s in zip(*T))):
        if all(det(*(T[:i]+[p]+T[i+1:]))*D>=0 for i in range(4)):yield p

def audit(K,g,M):
    # Enumerate points of 9K once and recover all possible lifts by inverting units.
    good=Counter()
    for z in lattice(K,9):
        for i in range(9):
            if gcd(i,9)!=1:continue
            v=tuple(i*x%9 for x in z)
            if all((x-y)%3==0 for x,y in zip(v,g)):good[v]+=1
    assert len(good)==27
    print('all lifts hit',len(good),'minimum witnesses',min(good.values()))
    # Work in the physical tetrahedron after applying an integral matrix of determinant 3.
    corners=[tuple(sum(u*v for u,v in zip(row,z)) for row in M) for z in K]
    assert abs(det(*(M+[(0,0,0)])))==3
    P=list(lattice(corners,2))
    D={tuple(x%3 for x in p) for p in P}
    Q=[{(x,y) for x,y,z in D if z==s} for s in [1,2]]
    print('ambient model',len(P),len(D),[sorted(q) for q in Q])
    return Q
U=audit([(1,0,0),(0,1,0),(-1,-1,0),(0,0,1)],(-1,1,1),
        [(1,0,1),(0,1,-1),(0,0,3)])
assert [tuple(sum(x)%3 for x in zip(*S)) for S in U]==[(1,2),(2,1)]
V=audit([(1,0,0),(-1,0,-1),(0,1,0),(0,-1,3)],(1,-1,-1),
        [(1,1,0),(1,0,1),(3,0,0)])
assert list(map(len,V))==[7,7]
