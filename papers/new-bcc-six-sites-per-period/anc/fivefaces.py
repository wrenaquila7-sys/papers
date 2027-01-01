"""Five-face exclusions at 6S. Exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import combinations,permutations,product
assert __debug__
def v(k):
    return tuple(int(i==k) for i in range(5))
def add(*a):
    return tuple(map(sum,zip(*a)))
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))
O=v(8)
s,t,P,R,D=map(v,range(5))
unit=(1,1,1)
def det(a):
    if not a:return Q(1)
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in a[1:]]) for i,x in enumerate(a[0]) if x)
def test(label,terms):
    m=[[Q(0)]*5 for i in range(5)]
    c=0
    for factor,pts,w in terms:
        assert len(w)==len(pts) and min(w)>0 and factor>0
        c+=factor*sum(w)**2
        for i,j in combinations(range(len(w)),2):
            a=sub(pts[i],pts[j])
            for l,h in product(range(5),repeat=2):
                m[l][h]+=factor*w[i]*w[j]*a[l]*a[h]
    d=det(m)
    e=det([r[:2] for r in m[:2]])
    assert min(e,d)>0
    bound=Q(c**3)*e/(27*d)
    print(label,'cost',c,'ratio',bound,'approx',float(bound))
    assert bound<Q(36864,125)
def edge(x,k=1):
    return k,(O,x),(1,1)
def cube(i):
    return ((O,P)[i&1],add(s,(O,R)[i>>1&1]),add(t,(O,D)[i>>2&1]))
def mark(i):
    return 1,cube(i),unit
def bary(i,k,x,y):
    return Q(k,10**9),cube(i),(x,y,1000-x-y)
# 433 with both smaller triples split across the four-label plane.
test('cube 34567',[bary(3,333,310,310),bary(4,175,397,397),bary(5,246,382,353),bary(6,246,353,382)])
# 444, any five selected cube corners include a noncoplanar four.
def canon(J):
    a=[]
    for p in permutations(range(3)):
        z=[sum(((i>>k)&1)<<p[k] for k in range(3)) for i in J]
        for r in range(8):a.append(tuple(sorted(i^r for i in z)))
    return min(a)
forms={(0,1,2,4),(0,1,2,5),(0,1,2,7),(0,1,6,7),(0,3,5,6)}
for J in combinations(range(8),5):
    assert any(canon(k) in forms for k in combinations(J,4))
for J in sorted(forms):
    used=[mark(i) for i in J if i or J!=(0,1,2,4)]
    for a,b in combinations(range(3),2):
        present={(i>>a&1,i>>b&1) for i in J}
        for h,k in product(range(2),repeat=2):
            if (h,k) not in present:
                x=cube((h<<a)+(k<<b))
                used.append(edge(sub(x[a],x[b])))
    test('cube '+''.join(map(str,J)),used)
# Parallel blocks on rectangular index set. The coordinates may be oblique.
def U(i,j):
    return add(s,(O,P)[i],(O,R)[j])
def V(i,j):
    return add(t,(O,P)[i],(O,R)[j])
z=add(sub(t,s),D)
test('diagonal',[edge(sub(V(1,1),U(0,0)),2),edge(z,2),
                 (1,(O,U(1,0),V(1,0)),unit),(1,(O,U(0,1),V(0,1)),unit)])
# Different planes on two four-count blocks with common side D.
def tri(i,j,k,l):
    return O,add(s,(O,P)[i],(O,D)[k]),add(t,(O,R)[j],(O,D)[l])
G=[tri(0,j,k,k) for j,k in product(range(2),repeat=2)]
for l in (0,1):
    mult=[0,2,3,2,3,3] if not l else [1]*6
    test('third '+str(l),[(h,x,unit) for h,x in zip(mult,G+[tri(1,0,0,l)]) if h]
           +[edge(add(s,P,D),mult[-1])])
test('same corner',[edge(add(s,P),9),edge(add(s,P,D),9),
    (1,G[0],(3,1,3)),(9,G[3],unit),(1,tri(0,0,0,1),(1,3,3))])
print('PASS')
