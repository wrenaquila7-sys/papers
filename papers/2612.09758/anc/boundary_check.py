"""Exact tests of Section 7. No floating-point estimates."""
from fractions import Fraction as Q
from math import comb as C, factorial, prod
from itertools import combinations, product, permutations
from collections import defaultdict, Counter
from random import Random
import subprocess
rng=Random(25122026)
def stamp(*a):
    print(subprocess.check_output(["date","-u","+%T"]).decode().strip(), *a,flush=True)
def words(n,r):
    return [sum(1<<i for i in s) for s in combinations(range(n),r)]
def pairs(n,r):
    for S in combinations(range(n),2*r):
        def rec(t):
            if not t:
                yield ()
            else:
                for i in range(1,len(t)):
                    for rest in rec(t[1:i]+t[i+1:]):
                        yield ((t[0],t[i]),)+rest
        yield from rec(S)
def data(n,r):
    V=words(n,r);D={x:i for i,x in enumerate(V)}
    adj=[sum(1<<j for j,y in enumerate(V) if (x^y).bit_count()==2) for x in V]
    return V,D,adj
def boundary(a,m):
    return sum((A&~m).bit_count() for i,A in enumerate(a) if m>>i&1)
def tak(d,k):
    b=2**d
    t=0
    for i in range(d):
        r=k%b
        t+=min(r,b-r)
        b//=2
    return t # multiplied by 2**d
def cube():
    S=[0]
    for i in range(2048):S.append(S[-1]+i.bit_count())
    for a in range(512):
        for b in range(a+1):
            assert S[a+b]>=S[a]+S[b]+b
            if b:
                x=min(a//2,(b+1)//2)+min((a+1)//2,b//2)
                assert x==b-int(a==b and a%2==1)
    t=0
    for d in range(1,11):
        for k in range(2**d+1):
            assert d*k-2*S[k]==tak(d,k)
            t+=1
    stamp("Takagi formula",t,"and binary digit superadditivity",512*513//2)

def matching():
    counts=0;cases=0;levels=0;nonlex=0
    for n in range(2,9):
        for r in range(1,n//2+1):
            L=n-r;V,D,adj=data(n,r);N=len(V);M=2**r
            cubes=[];edge_counts=Counter();joint=Counter()
            for P in pairs(n,r):
                assert sorted(P)==list(P) and all(a<b for a,b in P)
                W=[sum(1<<y for y in seq) for seq in product(*P)]
                ids=[D[x] for x in W]
                assert ids==sorted(ids)
                B=sum(1<<i for i in ids)
                cubes.append(B);counts+=1
                for i,j in combinations(ids,2):
                    if (V[i]^V[j]).bit_count()==2:
                        edge_counts[i,j]+=1
                if V[0] in W:joint.update(ids)
            assert len(cubes)==C(n,2*r)*factorial(2*r)//(M*factorial(r))
            assert len(edge_counts)==N*r*L//2
            assert all(z*N*L==len(cubes)*M for z in edge_counts.values())
            # Condition on X=V[0] to check the second point distribution
            for i,x in enumerate(V):
                j=(x^V[0]).bit_count()//2
                assert Q(joint[i],sum(joint.values()))==Q(1,M*C(L,j))
            diff=sum(C(r,i)*C(r,j)*C(L,j)*abs(i-j) for i,j in product(range(r+1),repeat=2))
            distgap=Q(diff,M*N)
            assert Q(sum(C(r,j)*C(L,j)*j for j in range(r+1)),N)==Q(r*L,n)
            # All masks up to 10 vertices. Then all cuts in the lex order plus random masks.
            full=(1<<N)-1
            initial={(1<<i)-1 for i in range(N+1)}
            masks=set(range(1<<N)) if N<=10 else {rng.getrandbits(N) for _ in range(40)}
            masks|=initial|{full-x for x in initial}
            for mask in masks:
                mu=Q(mask.bit_count(),N);cut=boundary(adj,mask)
                hits=[(mask&B).bit_count() for B in cubes]
                assert Q(sum(hits),M*len(cubes))==mu
                var=Q(sum(k*k for k in hits),M*M*len(cubes))-mu**2
                assert 0<=var<=distgap*Q(2*cut,N*r*L)
                avg=Q(sum(tak(r,k) for k in hits),M*len(cubes))
                assert Q(cut,N*L)>=avg
                if mask in initial or full-mask in initial:
                    assert Q(cut,N*L)==avg
                elif Q(cut,N*L)>avg:nonlex+=1
                cases+=1
            levels+=1
    assert nonlex
    stamp("matching cubes",counts,"families",cases,"slices",levels,"strict inequalities",nonlex)

def reconstruction():
    count=0
    for n in range(2,11):
        for r in range(1,n):
            L=n-r;V,D,adj=data(n,r);N=len(V)
            for m in range(1,N):
                t=max(i for i in range(r) if C(L+i,i)<=m)
                a=r-t-1;j=t+1
                mask=(1<<m)-1
                cut=boundary(adj,mask)
                assert all(x&((1<<a)-1)==(1<<a)-1 for x in V[:m])
                assert [x>>a for x in V[:m]]==words(n-a,j)[:m]
                internal=sum((adj[i]&mask).bit_count() for i in range(m))
                assert cut==m*a*L+(m*j*L-internal)
                assert 0<=cut-m*a*L<=min(m*j*L,Q(m*n*n,j))
                # On the residual slice group by the first chosen label.
                # All earlier groups are full, at most one is partial.
                blocks=Counter((x & -x).bit_length() for x in (v>>a for v in V[:m]))
                assert blocks[1]==C(L+t,t)
                last=max(blocks)
                for i in range(1,last):
                    assert blocks[i]==C(n-a-i,t)
                assert blocks[last]<=C(n-a-last,t)<=C(L+t,t)
                last_block=words(n-a-last,t)
                block_cut=sum((x^y).bit_count()==2
                        for x in last_block[:blocks[last]] for y in last_block[blocks[last]:])
                assert block_cut<=n*len(last_block)
                assert cut<=m*(a+1)*L+block_cut<=m*(a+1)*L+n*C(L+t,t)
                assert cut<=max(r,L)*N
                count+=1
    stamp("lex fixed-coordinate decompositions",count)
    for L in range(2,81):
        v=words(L+2,2);w=(L+2)//2
        m=C(L+2,2)-C(w,2)
        # Edges of J(L+2,2) counted by the common label in the pair of pairs
        c=Counter(i for A in combinations(range(L+2),2) if A[0]<L+2-w for i in A)
        assert all((x&((1<<(L+2-w))-1)!=0)==(i<m) for i,x in enumerate(v))
        assert sum(a*(a-1) for a in c.values())==2*L*(len(v)-2*C(w,2))+2*(w-2)*C(w,2)
    stamp("lex example",79)

def entropies():
    num=fib=0
    def entropy_scale(m,x):
        # exp(m h(x/m))
        return Q(m**m,x**x*(m-x)**(m-x))
    for n in range(2,8):
        for r in range(1,n//2+1):
            V,idx,adj=data(n,r);N=len(V)
            masks=set(range(1,1<<N)) if N<=10 else {rng.randrange(1,1<<N) for _ in range(30)}
            masks|={(1<<i)-1 for i in range(1,N+1)}
            for mask in masks:
                F=[x for i,x in enumerate(V) if mask>>i&1]
                cut=boundary(adj,mask)
                for k in range(1,n+1):
                    bsum=0
                    lcounts=Counter()
                    lcuts=Counter()
                    for I in combinations(range(n),k):
                        B=sum(1<<i for i in I);groups=defaultdict(list)
                        for x in F: groups[x&~B].append(x&B)
                        total=Q(0)
                        for y,A in groups.items():
                            a=len(A);l=r-y.bit_count();T=C(k,l)
                            x=[sum((v>>i)&1 for v in A) for i in I]
                            assert sum(x)==l*a
                            # k^2*a*gamma and a*B_k
                            gam=sum(abs(u-v) for u,v in combinations(x,2))
                            bd=a*l*(k-l)-2*sum((u^v).bit_count()==2 for u,v in combinations(A,2))
                            assert 0<=gam<=bd
                            bsum+=bd
                            lcounts[l]+=a
                            lcuts[l]+=bd
                            total+=Q(T,N)
                            assert Q(a,len(F))==Q(T,N)*Q(N,len(F))/Q(T,a)
                            # Chain rule on every nonempty residual fibre, exponent scaled by k*a
                            one=Q(T,a)**(k*a)
                            for v in x:
                                if v:one/=Q(C(k-1,l-1),v)**v
                                if a-v:one/=Q(C(k-1,l),a-v)**(a-v)
                            R=entropy_scale(k,l)**a/prod(entropy_scale(a,v) for v in x)
                            assert one==R and 1<=R<=Q(T*(k+1),a)**a
                            fib+=1
                        assert total<=1
                    assert bsum*n*(n-1)==cut*k*(k-1)*C(n,k)
                    for l,w in lcounts.items():
                        assert w==len(F)*C(r,l)*C(n-r,k-l)
                        assert lcuts[l]*len(F)*r*(n-r)==cut*l*(k-l)*w
                num+=1
    stamp("exact residual KL and edge identities",num,"families",fib,"fibres")

if __name__=="__main__":
    cube();matching();reconstruction();entropies()
    stamp("PASS")
