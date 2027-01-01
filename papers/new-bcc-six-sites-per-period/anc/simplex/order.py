from itertools import combinations, permutations, combinations_with_replacement as cwr, product
from collections import Counter
L=list(combinations(range(6),2))
triples=list(combinations(range(1,6),3))
four=list(combinations(range(2,6),3))
def normalize(g):
    return tuple(sorted(set(range(6))-set(g) if 0 in g else g))
index={t:triples.index(normalize(t)) for t in combinations(range(6),3)}
Q=[[L.index(p) for p in combinations(t,2)] for t in index]
inc=[[index[tuple(sorted((*p,k)))] for k in range(6) if k not in p] for p in L]
def ok(E,D,T):
    n=[0]*6
    for (i,j),z in zip(L,E):
        n[i]+=z
        n[j]+=z
    for (i,j),z,F in zip(L,E,inc):
        v=sum(D[a] for a in F)
        q=n[i]+n[j]+2*z-20-v
        if q<3*z or (not z and q) or T-12-n[i]-n[j]+2*z<v:
            return False
    for (g,id),e in zip(index.items(),Q):
        a,b,c=[E[k] for k in e]
        q=a+b+c-5-D[id]
        if q<0 or q>min(a*b,b*c,a*c):
            return False
    return True
def make():
    seen=set()
    for r in range(5):
        active=tuple(range(2,2+r))
        neg=[index[(0,1,i)] for i in active]
        D0=[i for i in range(10) if i not in neg]
        E0=[i for i,(a,b) in enumerate(L) if i and not(a<2 and b in active)]
        P=list(a+b+c for a,b,c in product(permutations(range(2)),permutations(active),permutations(range(2+r,6))))
        perms=[]
        for p in P:
            X=[L.index(tuple(sorted((p[i],p[j])))) for i,j in L]
            Y=[index[tuple(sorted(p[i] for i in t))] for t in triples]
            perms.append((X,Y))
        for d in range(3+r):
            for u in cwr(E0,d):
                E=[4]+[3-u.count(i) for i in range(1,15)]
                if min(E)<0: continue
                if any([E[i] for i in I]<E for I,J in perms):continue
                same=[J for I,J in perms if [E[i] for i in I]==E]
                for v in cwr(D0,2+r-d):
                    D=[v.count(i)-(i in neg) for i in range(10)]
                    if any([D[i] for i in J]<D for J in same):continue
                    if not ok(E,D,40-d):continue
                    orbit=[]
                    for I,J in perms:
                        A=[E[i] for i in I]
                        B=[D[i] for i in J]
                        key=[]
                        for j in range(1,6):
                            for i in range(j):
                                key.append(A[L.index((i,j))])
                                for k in range(i):
                                    key.append(B[index[(k,i,j)]])
                        orbit.append((key,''.join(str(x) for x in A+B).replace('-1','x')))
                    yield r,d,min(orbit)[1]
if __name__=='__main__':
    import sys
    P0=sorted(make())
    print(Counter((r,d) for r,d,s in P0),len(P0),file=sys.stderr)
    print(*(s for r,d,s in P0),sep='\n')
