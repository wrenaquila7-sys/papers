"""checks.py: the finite checks of Section 3 of the paper (Lemma 3.2, Lemma 3.5, Remark 3.7), see Appendix A.1.

Optional argument: a JSON file {k: {"best": {"points": [...], "N4": n}}} of further lattice-convex sets, on which the
conditions of the function test() are then checked as well."""
from collections import Counter
from itertools import combinations, product
import json
import sys
from math import prod

def mod(x,n=3): return tuple(t%n for t in x)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def mul(c,x): return tuple(c*a for a in x)
def vecs(a): return product(range(3),repeat=a)
def line(t): return all(sum(c)%3==0 for c in zip(*t))
def nullities():
    C=Counter()
    for h in range(5,10):
        for S in combinations(list(vecs(2)),h):
            L=[t for t in combinations(S,3) if line(t)]
            # Test linear dependence by enumerating all zero-sum functions
            # via recursive extension on an ordering of the columns.
            ind=[[S.index(i) for i in t] for t in L]
            def count(f):
                j=len(f)
                if j==h:return 1
                a={(-f[i]-f[k])%3 for i,k,l in ind if l==j}
                if len(a)>1:return 0
                return sum(count(f+[x]) for x in (a or range(3)))
            C[h,len(L),count([])]+=1
    print("size, lines, number of functions",sorted(C.items()))
    assert C=={(5,1,81):72,(5,2,27):54,(6,2,81):12,(6,3,27):72,(7,5,27):36,(8,8,27):9,(9,12,27):1}

def inside(v,h,n):
    x,y,z=v
    if h==5:return z>=0 and max(x+y,y-2*x,x-2*y)<=n-z
    d=n-x-y+2*z
    return min(d,8*y+d,3*d-8*z,8*x+3*d-8*z)>=0
def points(h,n):
    return [v for v in product(range(-n,n+1),range(-n,n+1),range(-n,3*n+1)) if inside(v,h,n)]
def models():
    for h,g in [(5,(-1,1,1)),(6,(1,-1,-1))]:
        inside9={mod(v,9) for v in points(h,9)}
        hist=Counter()
        for b in vecs(3):
            t=add(g,mul(3,b))
            c=sum(mod(mul(m,t),9) in inside9 for m in [1,2,4,5,7,8])
            hist[c]+=1
            assert c>0
        print("model",h,"kernel test",hist)
        assert mod(mul(3,g),9) not in inside9
        if h==5:
            six=[(-1,-2,1),(-1,1,1),(2,1,1),(-2,-1,2),(1,-1,2),(1,2,2)]
            for i,v in enumerate(six):
                assert inside(v,5,6) and mod(v)==mod(mul(1 if i<3 else -1,g))
        out=[]
        for sign in [1,-1]:
            r=mul(sign,g)
            d=[tuple(t//3 for t in sub(v,r)) for v in points(h,6) if mod(v)==mod(r)]
            S={mod((x+z,y-z) if h==5 else (x+y,x+z)) for x,y,z in d}
            print("model",h,"outside",sign,sorted(S))
            assert len(S)==(3 if h==5 else 7)
            out.append(S)
        if h==6:
            assert out==[{(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1)},
                         {(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2)}]
        if h==5:assert [tuple(sum(c)%3 for c in zip(*s)) for s in out]==[(1,2),(2,1)]
        # Actual ambient models with determinant three
        def image(v):
            x,y,z=v
            return (x+z,y-z,3*z) if h==5 else (x+y,x+z,3*x)
        A={tuple(i//3 for i in image(v)) for v in points(h,6) if mod(image(v))==(0,0,0)}
        B=[a for a in A if mod(a,2)==(0,0,0)]
        assert len(B)==len({mod(a,4) for a in B})==h
        assert len({mod(a) for a in A})==(15 if h==5 else 23)
        print("actual model",h,"A,k,N4",len(A),len({mod(x) for x in A}),len({mod(x,4) for x in A}))
        test(A)
def test(A):
    O={mod(x) for x in A}
    R={mod(x,4):x for x in sorted(A,reverse=True)}
    assert {mod(x) for x in R.values()}==O
    sizes=[]
    for p in product(range(2),repeat=3):
        S=[x for x in A if mod(x,2)==p]
        if not S:continue
        B=[x for x in R.values() if mod(x,2)==p]
        h=len(B)
        sizes.append(h)
        T={mod(x) for x in S}
        assert len({mod(x) for x in B})==h
        assert len(T)>h or len(S)==h
        def idx(x):return tuple(v//2%2 for v in x)
        for x,y in product(S,repeat=2):
            z=tuple(a//2 for a in add(x,y))
            assert z in A and mod(z)==mod(mul(-1,add(x,y)))
            assert mod(z,2)==mod(add(p,add(idx(x),idx(y))),2)
        for x,y,z in combinations(B,3):
            if line((x,y,z)):
                t=tuple(v//3 for v in add(x,add(y,z)))
                assert t in S and idx(t)==mod(add(idx(x),add(idx(y),idx(z))),2)
        if h>=5:
            for d in vecs(3):
                if not any(d):continue
                def ht(t):return sum(v*w for v,w in zip(d,t))%3
                H={ht(t) for t in T}
                if len(H)!=1:continue
                assert h<=6 and (h==5 or len(O)>=23)
                assert {x for x in vecs(3) if ht(x) in H} <= O
                assert len(T) in (5,6)
                L=next(t for t in combinations(T,3) if line(t))
                direction=mod(sub(L[1],L[0]))
                assert all(mod(sub(x,y)) in (direction,mod(mul(-1,direction)))
                           for x,y in combinations(T-set(L),2))
                if h==6:assert len(S)==6
                parts=[{x for x in O if ht(x)==i} for i in range(3) if i not in H]
                if h==6:assert min(map(len,parts))>=7
                else:
                    l,=[t for t in combinations([mod(x) for x in B],3) if line(t)]
                    D={mod(sub(a,b)) for a,b in combinations(l,2)}|{mod(sub(b,a)) for a,b in combinations(l,2)}
                    Q=[{mod(add(a,add(b,c))) for a,b,c in combinations(q,3)} for q in parts]
                    assert D&Q[0]&{mod(mul(-1,x)) for x in Q[1]}
    for x,y in combinations(R.values(),2):
        if mod(x)!=mod(y):continue
        t=tuple(c//3 for c in sub(y,x))
        a=add(x,t)
        b=sub(y,t)
        assert a in A and b in A and not line((mod(x),mod(x),mod(a)))
        assert mod(b,4)==mod(sub(mul(2,y),x),4) and mod(a,4)==mod(sub(mul(2,x),y),4)
    return len(O),len(R),sorted(sizes)
if __name__=="__main__":
    nullities()
    models()
    # Planar base conv{(0,0),(3,0),(0,3)} minus one point would spoil convexity.
    if len(sys.argv)>1:
        rows=json.load(open(sys.argv[1]))
        for k,v in rows.items():
            A=set(map(tuple,v['best']['points']))
            r=test(A)
            assert r[:2]==(int(k),v['best']['N4'])
            print('record',*r)
            if int(k)==18:
                assert r[1]>35
                print('18-point mask for record',sum(1<<(x+3*y+9*z) for x,y,z in set(map(mod,A))))
