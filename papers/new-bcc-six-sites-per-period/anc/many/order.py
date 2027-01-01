from itertools import combinations, permutations, combinations_with_replacement, product
L=list(combinations(range(6),2))
triples=list(combinations(range(1,6),3))
P=list(a+b for a,b in product(permutations(range(2)),permutations(range(2,6))))
def normalize(g):
    return tuple(sorted(set(range(6))-set(g) if 0 in g else g))
def patterns():
    p=set()
    for d in range(3):
      for e,f in product(combinations_with_replacement(L[1:],2-d),combinations_with_replacement(triples,d)):
        orbit=[]
        for s in P:
            c=sorted(tuple(sorted((s[i],s[j]))) for i,j in e)
            b=sorted(normalize([s[i] for i in t]) for t in f)
            E=[4]+[3-c.count(x) for x in L[1:]]
            D=[b.count(x) for x in triples]
            # prefer smaller blocks and larger face demands early
            key=[]
            for j in range(1,6):
                for i in range(j):
                    key += [E[L.index((i,j))]]
                    for k in range(i):
                        key += [D[triples.index(normalize((k,i,j)))]]
            orbit.append((key,''.join(map(str,E+D))))
        p.add(min(orbit)[1])
    return sorted(p)
if __name__=='__main__':
    P0=patterns()
    assert len(P0)==23
    print(*P0,sep='\n')
