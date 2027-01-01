"""Rim paths in cyclic x order. Width 6 in index units corresponds to a period."""
from itertools import permutations,product

def paths(k):
    for a in permutations(range(6),k):
        if a[0]!=min(a):continue
        for h in product((-1,0),repeat=k):
            s=[(a[(i+1)%k]-a[i])%6+6*h[i] for i in range(k)]
            if sum(s)==6:
                t=tuple(a[0]+sum(s[:j]) for j in range(k))
                yield t

def normal(a,r,d):
    u=[r+d*x for x in a[::d]]
    j=min(range(len(a)),key=lambda i:u[i]%6)
    return tuple(x-6*(u[j]//6) for x in u[j:]+[x+6 for x in u[:j]])

def run():
    result=set()
    for k,l in [(2,3),(2,4),(3,3)]:
        for a,b in product(paths(k),paths(l)):
            if len({x%6 for x in a+b})!=k+l:continue
            key=min(tuple(sorted((normal(a,r,d),normal(b,r,d)),key=lambda t:(len(t),t)))
                    for d in (1,-1) for r in range(6))
            result.add(key)
    return result

if __name__=='__main__':
    for a,b in sorted(run(),key=lambda p:(len(p[0]),len(p[1]),p)):
        print(len(a),*a,len(b),*b)
