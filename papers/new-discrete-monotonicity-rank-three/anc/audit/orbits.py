"""orbits.py: subsets of F_3^3 up to the affine bijections that preserve a marked plane. Used by audit_inputs.py."""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache
P=range(27)
R=list(product(range(3),repeat=3))
def enc(x,y,z):return 9*(x%3)+3*(y%3)+(z%3)
def mask(S):
    a=0
    for i in S:a|=1<<i
    return a
def el(m):return [i for i in P if m>>i&1]
def n(m):return m.bit_count()
def add(x,y):return enc(*(a+b for a,b in zip(R[x],R[y])))
neg=[add(x,x) for x in P]
plus=[[add(x,y) for y in P] for x in P]
def dot(x,y):return sum(a*b for a,b in zip(R[x],R[y]))%3
D=[x for x in P if x and x<neg[x]]
par=[[mask(x for x in P if dot(x,d)==i) for i in range(3)] for d in D]
planes=[p for s in par for p in s]
out={p:tuple(x for x in tr if x!=p) for tr in par for p in tr}
lines=sorted(set(mask((x,plus[x][d],plus[x][neg[d]])) for x in P for d in D))
plines={p:[l for l in lines if not l&~p] for p in planes}
def split(O,p):return sorted((O&x for x in out[p]),key=n)
def rho(O):return tuple(sum(n(O&p)==r for p in planes) for r in [9,8])
def rich(O):return sorted([p for p in planes if n(O&p)>=8],key=lambda p:-n(O&p))
def full(O):return [p for p in planes if not p&~O]
def nlines(O,p):
    return sum(not l&~O for l in plines[p])
def signature(O):
    return ' '.join(sorted((str(n(O&p))+'-'+'.'.join(str(10*n(x&O)+nlines(O,x)) for x in sorted(out[p],key=lambda x:(n(x&O),nlines(O,x)))) for p in rich(O)),reverse=True))
def gl2():
    return [(a,b,c,d) for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3]
def permutations(shift):
    for a,b,c,d in gl2():
      for u,v in product(range(3),repeat=2) if shift else [(0,0)]:
       for e,f in product(range(3),repeat=2):
        for h in [1,2]:
          yield tuple(1<<enc(h*x,u+e*x+a*y+b*z,v+f*x+c*y+d*z) for x,y,z in R)
def orbitlist(k,m):
    p=511 if m==9 else 510
    seen=set()
    G=list(permutations(m==9))
    for l in combinations(range(9,27),k-m):
      O=p|mask(l)
      if O in seen:continue
      orb={p|sum(g[i] for i in l) for g in G}
      seen.update(orb)
      yield O,len(orb)
    from math import comb
    assert len(seen)==comb(18,k-m)
def orb(k):
    return [(O,z) for m in (9,8) for O,z in orbitlist(k,m) if m==9 or not full(O)]
def display(O):return '/'.join(''.join(str(int(c)) if c else '.' for c in [O>>j&1 for j in range(i,i+9)]) for i in (0,9,18))
if __name__=='__main__':
  for k in range(15,24):
    orbs=orb(k)
    print(k,len(orbs),sorted(Counter(rho(O) for O,_ in orbs).items()))
    if k in (18,19):
     for O,z in orbs:
        if 4*len(full(O))+len(rich(O))-len(full(O))>=7 or len(rich(O))>=4:
            print(O,display(O),signature(O))
