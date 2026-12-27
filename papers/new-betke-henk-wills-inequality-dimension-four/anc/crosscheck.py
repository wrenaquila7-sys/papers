"""Redundant check at four and five. No calls to the production routines.

Use all eight terms for the volume of the cut box, with unbounded
integers. Recompute every consecutive row. Combine spanning sections
by an ordered extension recurrence with no ratio pruning.
"""
from bisect import bisect_left, bisect_right
from itertools import product
from math import comb

G=10**9

def rows(q,b,passes=4):
    s=q+1
    S=6000*b
    Q=q**3
    M=s**3-Q
    def up(a,d):return -(-a//d)
    widths=(S,S,6000*q)
    terms=[(sum(x*w for x,w in zip(mask,widths)),(-1)**sum(mask))
           for mask in product((0,1),repeat=3)]
    den=6*S*S*widths[2]
    end=sum(widths)
    def numerator(u):
        return sum(sign*max(u-offset,0)**3 for offset,sign in terms)
    def value(u):return numerator(u)*G//den
    def inverse(y):
        return bisect_right(range(end+1),den*y,key=lambda u:G*numerator(u))-1
    times={S}
    for j in range(25):
        x=(12+j)*S//12
        times.add(x)
        for _ in range(3):
            x=up(q*S+x,s)
            times.add(x)
    times=sorted(times)
    base={x:value(x) for x in times}
    for i in range(M+1):
        L=base.copy()
        for _ in range(passes):
            for x in reversed(times):
                dest=times[bisect_left(times,up(q*S+x,s))]
                r=(q*S+x)//(q*s)
                z=S+x//q
                u=times[bisect_right(times,z)-1]
                y=max(L[u],value(inverse(L[u])+z-u))
                # First grid point satisfying both necessary inequalities.
                def ok(a):
                    v=numerator(a)
                    w=Q*numerator(a+r)
                    return (s**3*v-w)*G>=i*L[x]*den and (x<dest or (s**3-i)*v>=w)
                first=bisect_left(range(end+1),True,key=ok)
                L[dest]=max(L[dest],(i*L[x]+Q*y)//s**3,value(first-1))
            for x,y in reversed(list(zip(times,times[1:]))):
                L[x]=max(L[x],L[y]*x**3//y**3)
            delay=0
            for x in times:
                delay=max(delay,inverse(L[x])-x)
                L[x]=max(L[x],value(x+delay))
        p=max(q,min(comb(q+2,3),up(Q*i,M)))
        for x in times:
            cut=q*S-x
            y=bisect_right(times,cut//q)
            V=L[S]*cut**3//(q*S)**3
            if y:V=max(V,L[times[y-1]])
            if y<len(times) and times[y]<=S:
                V=max(V,L[times[y]]*cut**3//(q*times[y])**3)
            p=max(p,up(Q*(L[x]-G+V),L[x]))
        yield max(G//6,L[S]),p

def combine(q,table):
    # At fixed total increase and count store just the least volume.
    Q=q**3
    states={(0,0):0}
    scores=[]
    for t in range(1,7):
        nxt={}
        for (n,p),V in states.items():
            for i,(v,a) in enumerate(table):
                if V+v>G or p+a>Q:continue
                key=n+i,p+a
                if nxt.get(key,G+1)>V+v:nxt[key]=V+v
        states=nxt
        scores.append([(n,G-V) for (n,p),V in states.items()
                       if n*q*q-(2*q+1)*p>=q*q*((q+1)**2+1)])
    return scores[1:]

if __name__=='__main__':
    actual={}
    with open('growth.txt') as f:
        for line in f:
            q,s,b,i,v,p=map(int,line.split())
            if s==q+1 and q in (4,5):actual[q,b,i]=v,p
    expected={}
    for q in [4,5]:
        for b in [q,q+2]:
            table=list(rows(q,b))
            for i,row in enumerate(table):expected[q,b,i]=row
            if b!=q:continue
            scores=combine(q,table)
            maxima=[max(row,default=(0,0))[0] for row in scores]
            assert maxima==([60,53,0,0,0] if q==4 else [83,69,0,0,0])
            if q==5:assert max(w for n,w in scores[0] if n>=82)==13683368
            print('q',q,'maxima at lengths 2 through 6',maxima)
    assert expected==actual
    print(len(expected),'consecutive small rows agree')
    weak=max(combine(5,list(rows(5,5,passes=0)))[0])[0]
    assert weak>83
    print('omitting growth passes at five allows',weak)
