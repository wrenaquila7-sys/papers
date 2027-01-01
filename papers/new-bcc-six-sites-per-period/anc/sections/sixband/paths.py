import itertools
seen=set()
for i in range(1,6):
 for j,k in itertools.combinations((x for x in range(1,6) if x!=i),2):
    G=((0,i),(j,k))
    def f(z,d):
        return tuple(sorted(tuple(sorted(((x-z)*d)%6 for x in e))for e in G))
    p=min(f(z,d) for z in range(6) for d in [1,-1])
    if p in seen:continue
    seen.add(p)
    print(i,j,k)
