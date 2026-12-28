"""Finite checks for the paper (main.tex), standard library only.
All assertions are exact unless inside floating_probes. Use python3 -I.
"""
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction as Q
from math import comb as C, factorial, log, prod, isclose
from collections import Counter, defaultdict
from random import Random
from subprocess import check_output
rng=Random(25122026)
def stamp(*a):
    print(check_output(["date","-u","+%T"]).decode().strip(), *a,flush=True)

def h_deficit_le(j,x,bound):
    # H_j(x) <= bound by an integer-power test
    q=max(x,1-x)
    return (q-bound)**j<=q**(j+1) if bound<q else True

def rational_profiles():
    count=eq=0
    def Z(i): return i**i  # 0^0 is 1
    for D in range(1,6):
        for l in range(1,8):
            n=l*D
            for tab in combinations_with_replacement(range(D+1),l):
                f=tab[::-1]
                S=sum(f); B=max(S,n-S)
                A=sum((l-1-2*i)*k for i,k in enumerate(f))
                assert A==sum(x-y for x,y in combinations(f,2))
                K=S*(n-S)-D*A
                assert 0<=K<=S*(n-S)
                # Multiply log inequality by nB and exponentiate. K here is n^2 K_X.
                lhs=Z(D)**(l*B)*Z(K)*Z(B*B)
                rhs=prod(Z(x)*Z(D-x) for x in f)**B*Z(K+B*B)
                assert lhs>=rhs,(f,K)
                if K:
                    lo=Q(K,B*B+K)
                    heights=[Q(x,D) for x in f]
                    char=(S*2<=n and set(heights)<={1,lo}) or (S*2>=n and set(heights)<={0,1-lo})
                    assert (lhs==rhs)==char,(f,lo)
                eq+=lhs==rhs
                count+=1
    stamp("integer entropy inequalities + equality",count,"tight",eq)
    # Breakpoint transformation on a rescaled two-level interval
    steps=0
    for X,Y,S in product(range(1,10),repeat=3):
        if Y>=X:continue
        x,y,s=Q(X,10),Q(Y,10),Q(S,10)
        b=s*x+(1-s)*y;c=s*(1-s)*(x-y)
        i=c/(1-b);k=1-c/b
        assert 0<i<s<k<1
        for t in [i,s,k]:
            u=b+c/t;v=b-c/(1-t)
            assert 1>=u>=v>=0 and t*u+(1-t)*v==b
            assert (t-t*t)*u+((1-t)**2-(1-t))*v==c
        steps+=1
    stamp("two-height endpoint moves",steps)
    for j in range(2,15):
        for a in range(1,j):
            c=C(j,a)
            for u in (Q(i,31) for i in range(32)):
                v=min(u,1-u)
                for x in [u,c-1+u]:
                    assert x*(1-x/c)>=v*(1-v/c)
                assert v*(1-v/c)>=v-Q(j+1,2*j)*v*v
                assert h_deficit_le(j,u,(v-Q(j+1,2*j)*v*v)/j)
    stamp("mixed product comparison, rational powers through j=14")

def words(n,r):
    return [sum(1<<i for i in s) for s in combinations(range(n),r)]
def graph(v,neighbor):
    return [sum(1<<i for i,y in enumerate(v) if neighbor(x,y)) for x in v]
def neighbors(x,y):return (x^y).bit_count()==2
def subsets_max(adj):
    assert len(adj)<=20
    # DP adding one vertex, direct edge inc by its earlier neighbours
    num=1<<len(adj)
    edges=bytearray(num);best=[0]*(1+len(adj))
    for b in range(1,num):
        k=b.bit_count()
        t=b&(b-1);v=(b-t).bit_length()-1
        edges[b]=edges[t]+(adj[v]&t).bit_count()
        if edges[b]>best[k]:best[k]=edges[b]
    return edges,best

def blocks():
    count=graphs=0;strict=0
    for L in range(1,9):
        for a in range(1,L+1):
            for b in range(0,a+1):
                j=a+b
                if C(L,a)*C(L,b)>16:continue
                V=list(product(words(L,a),words(L,b)))
                adj=graph(V,lambda x,y:(x[0]==y[0] and neighbors(x[1],y[1])) or
                           (x[1]==y[1] and neighbors(x[0],y[0])))
                ed,be=subsets_max(adj)
                count+=len(ed)-1;graphs+=1
                for z,E in enumerate(be[1:],1):
                    y=Q(z*factorial(j),L**j);d=Q(2*E,z)
                    c=C(j,a)
                    assert d+j<=j*L-L*(1-y/c)
                    deficit=y*(1-(d+j)/(j*L))
                    assert h_deficit_le(j,y%1,deficit),(L,a,b,z,d)
                    # Deliberately false strengthening: delete the floor term.
                    if y>1 and deficit<y-(y%1):strict+=1
    stamp("induced Cartesian subfamilies",count,"graphs",graphs,"negative control",strict)
    assert strict
    total=0
    for L,j in [(2,2),(3,2),(4,2),(2,3),(3,3),(2,4),(3,4),(2,7)]:
        orbits=list(combinations_with_replacement(range(L),j))
        wt=Counter(tuple(sorted(t)) for t in product(range(L),repeat=j-1))
        for m in range(1,1<<len(orbits)):
            F={o for i,o in enumerate(orbits) if m>>i&1}
            # Some coordinates can agree. Count ordered last-coordinate resamplings.
            z=w=0
            for prefix,k in wt.items():
                u=sum(tuple(sorted(prefix+(l,))) in F for l in range(L))
                w+=k*u;z+=k*u*u
            p=Q(w,L**j)
            assert h_deficit_le(j,p,p-Q(z,L**(j+1)))
            total+=1
    stamp("symmetric grid events including repeated labels",total)

def inversions(x,n):
    return sum((x>>k)&1 for i in range(n) if not (x>>i&1) for k in range(i+1,n))
def prefix(x,n):
    return [(x&((1<<i)-1)).bit_count() for i in range(n+1)]
def shifts(x,n):
    return [x^(1<<i)^(1<<k) for i,k in combinations(range(n),2) if (x>>i)&1==0 and x>>k&1]
def shifted_ideals(V,n):
    # Topological vertex order, independent of the edge-count DP
    order=sorted(V,key=lambda x:inversions(x,n))
    need={x:set(shifts(x,n)) for x in V}
    active=set()
    def f(i):
        if i==len(order):
            yield tuple(active)
            return
        x=order[i]
        yield from f(i+1)
        if need[x].issubset(active):
            active.add(x);yield from f(i+1);active.remove(x)
    yield from f(0)
def conditional(F,n,r):
    tests=0
    for i,k,t in combinations(range(n+1),3):
        a=(1<<k)-(1<<i);b=(1<<t)-(1<<k)
        groups=defaultdict(Counter)
        for x in F:groups[x&~(a|b)][(x&a).bit_count()]+=1
        for X,c in groups.items():
            A=r-X.bit_count();prev=Q(0)
            for d in range(max(0,A-(t-k)),min(k-i,A)+1):
                rate=Q(c[d],C(k-i,d)*C(t-k,A-d))
                assert prev<=rate<=1
                prev=rate;tests+=1
    return tests

def shifts_check():
    tests=ideals=monotone=loc=0
    for n in range(2,8):
        for r in range(1,n//2+1):
            V=words(n,r);idx={x:i for i,x in enumerate(V)}
            adj=graph(V,neighbors);best=[0]*(len(V)+1)
            if len(V)<=20:
                ed,opt=subsets_max(adj)
                if len(V)<=15:
                    for i,k in combinations(range(n),2):
                        pairs=[(1<<idx[x],1<<idx[x^(1<<i)^(1<<k)]) for x in V if x>>k&1 and not x>>i&1]
                        for m in range(1,len(ed)):
                            a=m
                            for u,v in pairs:
                                if m&u and not m&v:a^=u|v
                            assert a.bit_count()==m.bit_count() and ed[a]>=ed[m]
                            tests+=1
            for F in shifted_ideals(V,n):
                if not F:continue
                edges=sum(neighbors(x,y) for x,y in combinations(F,2))
                assert edges==sum(inversions(x,n) for x in F)
                best[len(F)]=max(best[len(F)],edges);ideals+=1
                if n<=6:monotone+=conditional(F,n,r)
                for w in range(1,n-r):
                    l=max(r-w,0)
                    def key(x):return (l-(x&((1<<l)-1)).bit_count(),(x>>(r+w)).bit_count(),
                                       (x>>l)&((1<<(r+w-l))-1))
                    d0=len(F).bit_length()-1
                    cross=sum(neighbors(x,y) and key(x)!=key(y) for x,y in combinations(F,2))
                    assert cross<=len(F)*(2*d0*w+d0*d0)
                    for x in F:
                        a,b,_=key(x)
                        assert (x>>r).bit_count()<=d0
                        if w>=d0:
                            for u in range(a+1):
                                for v in range(b+1):
                                    assert len(F)>=C(w-d0,u)*C(w-d0,v)
                        loc+=1
            if len(V)<=20:assert opt==best
            assert all(best[m]==C(m,2) for m in range(n-r+2))
    stamp("compressions",tests,"shifted families",ideals,"conditional slice fractions",monotone,
          "localization checks",loc)

def exact_paths():
    # Build upper hull by pooling adjacent intervals. Count dominating paths
    # separately by a lattice-walk recurrence, including the ballot constraint.
    def hull(Y):
        H=[]
        for i,y in enumerate(Y):
            while len(H)>1:
                a,u=H[-2];b,v=H[-1]
                if (v-u)*(i-b)>(y-v)*(b-a):break
                H.pop()
            H.append((i,y))
        return H
    def above(heights):
        tab=[1]
        for bound in heights[1:]:
            tab=[0 if j<bound else u+v for j,(u,v) in enumerate(zip(tab+[0],[0]+tab))]
        return tab[int(heights[-1])]
    ballot={}
    for d in range(1,21):
        for a in range(d+1):
            cnt=above([Q(i*a,d) for i in range(d+1)])
            assert cnt*d>=C(d,a)
            assert (d+1)*C(d,a)*a**a*(d-a)**(d-a)>=d**d
            ballot[d,a]=cnt
    cnt=strict=extras=0
    for n in range(1,13):
        for r in range(n//2+1):
            for x in words(n,r):
                cnt+=1
                Y=prefix(x,n); H=hull(Y)
                heights=[Q(0)];slopes=[];lower=1
                for (a,b),(d,e) in zip(H,H[1:]):
                    slope=Q(e-b,d-a)
                    assert 0<=slope<=1
                    if slopes:assert slope<slopes[-1]
                    slopes.extend([slope]*(d-a))
                    heights.extend([b+slope*(u-a) for u in range(a+1,d+1)])
                    lower*=ballot[d-a,e-b]
                assert all(y<=z for y,z in zip(Y,heights))
                # Product counts only those passing through all chord endpoints.
                tot=above(heights)
                assert above(Y)>=tot>=lower
                if Y==[0,0,1,1,1,2]:assert tot==2 and lower==1
                extras+=tot>lower
                # Independent computation via pair differences of slopes.
                NK=r*(n-r)-sum(x1-x2 for x1,x2 in combinations(slopes,2))
                assert NK>=0
                gap=sum(heights)-sum(Y)
                assert 2*inversions(x,n)==NK+2*gap
                strict+=bool(gap)
                for R in [1,2,3]:
                    assert len(H)-1<=sum(k+1 for k in range(1,R+1))+n//(R+1)
    stamp("hull geometry + dominated path counts",cnt,"nonzero area corrections",strict,
          "strict ballot products",extras,"ballot and binomial mode tests",len(ballot))

def constructions():
    import math
    count=0
    for L in range(2,17):
        for t in range(1,L):
            k=math.isqrt(t); N=L+t+1
            hist={i:C(i-1,k-1)*C(N-i,t+1-k) for i in range(k,N+1)}
            assert sum(hist.values())==C(N,t+1)
            assert sum(i*f for i,f in hist.items())*(t+2)==k*(N+1)*C(N,t+1)
            assert C(L+t+1-k,t+1-k)*2**(k-1)<=C(L+t,t)
            if N<=15:
                groups=defaultdict(list)
                for z in combinations(range(1,N+1),t+1):groups[z[:k]].append(z)
                for p,V in groups.items():
                    degree=(t+1-k)*(L+k-p[-1])
                    assert len(V)==C(N-p[-1],t+1-k)
                    assert sum(len(set(V[0])-set(y))==1 for y in V)==degree
                    count+=1
    stamp("prefix group degrees against direct adjacency",count)
    total=0
    for L in range(2,11):
        for j in range(1,min(4,L)+1):
            W=words(L,j);adj=graph(W,neighbors)
            for ell in range(L+1):
                F=sum(1<<i for i,x in enumerate(W) if x<1<<ell)
                n1=F.bit_count()
                assert n1==C(ell,j)
                e1=sum((z&F).bit_count() for i,z in enumerate(adj) if F>>i&1)
                e2=sum((z&~F).bit_count() for i,z in enumerate(adj) if not F>>i&1)
                assert e1==n1*j*(ell-j)
                assert e2==(len(W)-2*n1)*j*(L-j)+e1
                total+=1
    stamp("complete and complementary block edge counts",total)

def floating_probes():
    # Supplementary checks only, never used as proof.
    def G(j,y):
        q=y-int(y)
        return int(y)+max(q**(1+1/j),2*q-1+(1-q)**(1+1/j))
    for j in range(1,101):
        for _ in range(100):
            x=10*rng.random(); y=10*rng.random()
            assert G(j,x)+G(j,y)<=G(j,x+y)+2e-13
            assert (1-1/j)*x<=G(j,x)+2e-13
            assert G(j,x)<=x+2e-13
            assert abs(G(j,x)-G(j,y))<=2*abs(x-y)+2e-13
    stamp("FLOAT superadditivity and slopes",10000)
    # Lower-bound constructions on all three polynomial transitions.
    tcount=0
    for L in [1000,10000,100000,1000000]:
        for j in range(1,6):
            T=L**j/factorial(j)
            for a in [1.25*(L/j)**(-.5),.18,.5,1,1.7,.99*(L/(j+1))**.5]:
                m=round(a*C(L+j,j))
                if m<=L+1:continue
                P=math_ceil(4*(1+m/T))
                N=L+j+1-P
                if L>=10000:assert P*C(N,j)>=m
                if P*C(N,j)<m:continue
                x=m/C(L+j,j)
                b=j*L*G(j,x)/x
                full,rem=divmod(m,C(N,j))
                deg2=full*C(N,j)*j*(N-j)
                if rem:
                    lo,hi=j-1,N
                    while hi-lo>1:
                        mid=(lo+hi)//2
                        if C(mid,j)>rem:hi=mid
                        else:lo=mid
                    c1=C(lo,j)*j*(lo-j)
                    lo,hi=j-1,N
                    while hi-lo>1:
                        mid=(lo+hi)//2
                        if C(mid,j)>=C(N,j)-rem:hi=mid
                        else:lo=mid
                    c2=(C(N,j)-2*C(hi,j))*j*(N-j)+C(hi,j)*j*(hi-j)
                    deg2+=max(c1,c2)
                if L>=1000000: assert abs(deg2/(m*b)-1)<.03,(j,a,L)
                tcount+=1
    stamp("FLOAT attainable degrees on polynomial scales",tcount)

if __name__=='__main__':
    from math import ceil as math_ceil
    rational_profiles();blocks();shifts_check();exact_paths();constructions();floating_probes()
    stamp("PASS")
