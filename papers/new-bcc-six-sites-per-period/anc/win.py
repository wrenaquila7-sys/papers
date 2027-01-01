from itertools import combinations,permutations,product
from collections import Counter
col=range(5)
pairs=list(combinations(col,2))
def windows():
    for o in permutations(range(1,5)):
        cycle=(0,)+o
        arcs=[]
        for i,j in pairs:
            a,b=cycle.index(i),cycle.index(j)
            arcs.append(frozenset((cycle+cycle)[a:b+5*(b<a)]))
        for flag in product([0,1],repeat=10):
            short=[a for a,b in zip(arcs,flag) if b]
            long=[a for a,b in zip(arcs,flag) if not b]
            if any(a<=b for a in long for b in short):continue
            if any(len(a|b)==5 for a,b in combinations(short,2)):continue
            G=[]
            for (i,j),b in zip(pairs,flag):
                d=int(cycle.index(i)>cycle.index(j))
                G.append([(d,0),(d-1,0),(d+b,-1),(d+b-1,-1)])
            yield G
def relabel(G,perm):
    for i,j in pairs:
        a,b=perm[i],perm[j]
        if a<b:yield G[pairs.index((a,b))]
        else:yield [(-x,-y) for x,y in G[pairs.index((b,a))]]
def codes(g,one=False):
    for perm in permutations(col):
        G=list(relabel(g,perm))
        P,Q,R,S=G[0]
        a,b=Q[0]-P[0],Q[1]-P[1]
        c,d=R[0]-P[0],R[1]-P[1]
        for s,t,flip in product([1,-1],[1,-1],[0,1]):
            shifts=[(0,0)]
            key=[]
            for (i,j),A in zip(pairs,G):
                B=[(s*(d*x-c*y),t*(a*y-b*x)) for x,y in A]
                if flip:B=[(y,x) for x,y in B]
                B.sort()
                if i==0:shifts.append(B[0])
                dx,dy=shifts[i]
                u,v=shifts[j]
                key.extend((x+dx-u,y+dy-v) for x,y in B)
            yield tuple(key)
def unique():
    seen=set()
    counts=Counter()
    for g in windows():
        key=next(codes(g))
        if key in seen:continue
        seen.update(codes(g))
        yield g
if __name__=='__main__':
 print('raw',sum(1 for g in windows()),flush=True)
 import sys
 with open(sys.argv[1] if len(sys.argv)>1 else "w.txt","w") as f:
    for i,g in enumerate(unique()):
        print(*(z for a in g for p in a for z in p),file=f)
 print('canonical',i+1)
 assert i+1==66
