"""Burnside counts of labelled and inequivalent six-fan words. No optimization."""
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError
n=6
def fixed(r,e,swap):
    # spoke and rim positions under i -> e*i+r, with an optional axis swap
    V=[(e*i+r)%n for i in range(n)]
    E=[(j-(e==-1))%n for j in V]
    flip=[0,2,1,3]if swap else list(range(4))
    S=[s for s in product(range(4),repeat=n)if all(s[V[i]]==flip[s[i]]for i in range(n))]
    R=[b for b in product(range(2),repeat=n)if all(b[E[i]]==b[i] for i in range(n))]
    return Counter(sum(int((s[i]|s[(i+1)%n]|b[i])>0)for i in range(n))for s in S for b in R)
raw=fixed(0,1,0);total=Counter()
for p in product(range(n),(1,-1),range(2)):total.update(fixed(*p))
assert sum(raw.values())==2**18 and all(t%24==0 for t in total.values())
count=[total[i]//24 for i in range(7)]
assert count[0]==1 and sum(count[1:4])==55 and count[4]==298
print('marked labelled orbits')
for i,w in enumerate(count):print(i,raw[i],w)
for k in [1,2,3]:
    starts=sum(count[5:])*k
    print(k,'start(s) per orbit',starts,'starts',starts*24*600,'trial points at cap',
          'serial elapsed h',round(starts*283/(51*3)/3600,2),round(starts*1114/(291*2)/3600,2))
