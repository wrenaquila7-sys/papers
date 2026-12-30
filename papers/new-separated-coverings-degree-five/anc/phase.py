"""Exact periodic cell and degree counts for BCC, A15, C15.
No dependency beyond Python's standard library. Sites are given
in units where the cube has side 8.
"""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
from collections import Counter
P=8
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return tuple(a[j]*b[k]-a[k]*b[j] for j,k in [(1,2),(2,0),(0,1)])
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def sq(a):return dot(a,a)
def mod(a):return tuple(x%P for x in a)
def edge(a,b):
    assert a<b
    return mod(a),sub(b,a)
def generators():
    bcc=[(0,0,0),(4,4,4)]
    a15=bcc+[(2,0,4),(6,0,4),(4,2,0),(4,6,0),(0,4,2),(0,4,6)]
    c15=[mod(tuple(x+y for x,y in zip(p,q)))
         for p in [(0,0,0),(2,2,2),(5,5,5),(5,7,7),(7,5,7),(7,7,5)]
         for q in [(0,0,0),(0,4,4),(4,0,4),(4,4,0)]]
    return {'BCC':bcc,'A15':a15,'C15':c15}
def verify_cell(h,sites):
    assert all(mod(p) in sites for p in h)
    assert all(0<=sum(coord)<4*P for coord in zip(*h))
    a=h[0]
    b,c,d=(sub(p,a) for p in h[1:])
    D=dot(b,cross(c,d)); assert D!=0
    # Q0/(2D) is the circumcentre.
    v=[(sq(b),cross(c,d)),(sq(c),cross(d,b)),(sq(d),cross(b,c))]
    Q0=tuple(2*D*a[j]+sum(s*w[j] for s,w in v) for j in range(3))
    if D<0:Q0=tuple(-x for x in Q0)
    den=2*abs(D)
    def norm(p):return sum((x-den*y)**2 for x,y in zip(Q0,p))
    r=norm(a)
    assert all(norm(p)==r for p in h)
    for site in sites:
        # Every nearest point of this coset is among the 2^3 corners.
        base=[z+P*((x-den*z)//(P*den)) for z,x in zip(site,Q0)]
        for p in product(*[(z,z+P) for z in base]):
            s=norm(p)
            assert s>r or (s==r and p in h)
    return abs(D),Q(r,den**2)
def read(name):
    cells=[]
    for row in Path('phases',name+'.dat').read_text().splitlines():
        z=list(map(int,row.split()))
        assert len(z)==12
        cells.append(tuple(sorted(tuple(z[i:i+3]) for i in (0,3,6,9))))
    return cells
def verify(name,sites):
    assert len(sites)==len(set(sites))
    cells=read(name)
    assert len(cells)==len(set(cells))
    mass,rad=zip(*(verify_cell(h,sites) for h in cells))
    assert sum(mass)==6*P**3
    R=max(rad)
    sizes=[]
    for s,t in product(sites,repeat=2):
        if s==t:sizes.append(P*P);continue
        sizes.append(sum(min(x%P,(-x)%P)**2 for x in sub(s,t)))
    Tmin=Q(3*min(sizes),8)/R
    assert Tmin>=Q(650,1000)
    inc=[[edge(*pair) for pair in combinations(h,2)] for h in cells]
    degrees=Counter(key for g in inc for key in g)
    assert set(degrees.values())<=set([4,5,6])
    C=E=J=0;counts=Counter()
    for keys in inc:
        f=sum(degrees[e]==5 for e in keys)
        T=sorted(Q(3*sq(e[1]),8)/R for e in keys)
        counts[(f,tuple(T))]+=1
        if T[0]<=Q(3,4):
            C+=1
            J+=int(T[3]<=Q(925,1000) and T[5]<=Q(11,10))
        if T[0]>Q(763,1000) and T[5]<Q(6,5):
            E+=max(f-4,0)
    print(name,'sites',len(sites),'cells',len(cells),'radius squared',R,'minimum T',Tmin)
    for (f,T),n in sorted(counts.items()):
        print(' ',n,'cells, f',f,'T',*[str(t) for t in T])
    print(' C J E',C,J,E,'balance',2*(C-J)+220*J-55*E)
    assert 2*(C-J)+220*J>=55*E
if __name__=='__main__':
    for name,sites in generators().items():verify(name,sites)
