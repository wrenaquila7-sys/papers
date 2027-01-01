"""The index-five and index-six bcc examples, in units of 2/sqrt(5)."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use assertions")
def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))
def norm(v):
    return sum(x*x for x in v)
neighbours=[v for v in product(range(-2,3),repeat=3) if 0<norm(v)<=5 and len({x%2 for x in v})==1]
assert len(neighbours)==14
origin=(0,0,0)
tets=[(origin,)+t for t in combinations(neighbours,3)
      if all(norm(diff(a,b))<=5 for a,b in combinations(t,2))]
assert len(tets)==24
for t in tets:
    assert sorted(norm(diff(a,b)) for a,b in combinations(t,2))==[3]*4+[4]*2
rainbow=lambda a:sum(a)%5
column=lambda a:(a[0]+2*a[1])%5
for f,expected in [(rainbow,{4:30}),(column,{3:20,4:10})]:
    count=Counter(len(set(map(f,t))) for t in tets)
    assert {k:v*5 for k,v in count.items()}=={k:v*4 for k,v in expected.items()}
    print("tetrahedra per period by number of colours",expected)
sizes=Counter(map(rainbow,neighbours))
assert not sizes[0]
word=''.join(str(sizes[(j-i)%5]) for i,j in combinations([0,2,1,4,3],2))
assert word=='4334343443'
print("rainbow sizes",word)
P,Q=(3,1),(-1,3)
pts=[(0,0),(2,0),(1,1),(2,2),(3,3)]
assert [column(a) for a in pts]==[0,2,3,1,4]
assert column(P)==column(Q)==0 and P[0]*Q[1]-P[1]*Q[0]==10
w=list(map(int,Path("w.txt").read_text().splitlines()[0].split()))
assert len(w)==80
E=D=0
for i,(a,b) in enumerate(combinations(pts,2)):
    x,y=diff(b,a)
    for h in range(4*i,4*i+4):
        u,v=w[2*h:2*h+2]
        p=(x+u*P[0]+v*Q[0],y+u*P[1]+v*Q[1])
        matches=[c for c in neighbours if c[:2]==p]
        if matches:E|=1<<h
        if len(matches)==2:D|=1<<h
assert (E,D)==(250120350259,77716357650)
print("column masks",E,D)
# A doubled projection has a lift at each end of a vertical face
# on either endpoint column. Check the two required triangular cliques.
for c in neighbours:
    x,y,z=c
    if x==y==0:continue
    if (x,y,z-2) in neighbours:
        for tri in ((origin,c,(0,0,2)), (origin,c,(x,y,z-2))):
            assert any(set(tri)<=set(t) for t in tets)

def det(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))

def coords(v):
    x,y,z=v
    return (y+z)//2,(x+z)//2,(x+y)//2

for form,expected in [((1,1,1),[2,3,3,3,3]), ((1,1,2),[2,2,3,3,4])]:
    def residue(v):
        return sum(x*y for x,y in zip(form,coords(v)))%6
    assert all(len(set(map(residue,t)))==4 for t in tets)
    groups=[[v for v in neighbours if residue(v)==r] for r in range(1,6)]
    assert sorted(map(len,groups))==expected
    for block in groups:
        if len(block)==4:
            assert det(*(diff(v,block[0]) for v in block[1:]))==0
    print("six-colour kernel",form,"sizes",expected)
print("PASS")
