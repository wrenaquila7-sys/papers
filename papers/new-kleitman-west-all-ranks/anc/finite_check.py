from fractions import Fraction as Q
from math import comb as C
from random import Random
from subprocess import check_output
from itertools import combinations
from collections import Counter
import sys
sys.path.insert(0,'.')
from check import subsets_max,h_deficit_le
from boundary_check import boundary,data
rng=Random(102512)
def stamp(*a):print(check_output(['date','-u','+%T']).decode().strip(),*a,flush=True)
def test():
    masks=0;links=0;asym=0
    for n in range(2,11):
        for r in range(1,n):
            V,idx,adj=data(n,r);N=len(V);L=n-r
            if N<=20:
                _,be=subsets_max(adj)
                for m,E in enumerate(be):
                    assert h_deficit_le(r,Q(m,N),Q(m*r*L-2*E,N*r*L))
                masks+=2**N
            if r==1:continue
            dots=[sum(1<<i for i,x in enumerate(V) if x>>k&1) for k in range(n)]
            cases=set(range(1<<N)) if N<=10 else {rng.getrandbits(N) for _ in range(60)}
            for A in cases:
                cut=boundary(adj,A)
                pa=[(A&d).bit_count() for d in dots]
                gam=sum(abs(i-j) for i,j in combinations(pa,2))
                subcuts=[sum((adj[i]&d&~A).bit_count() for i in range(N) if (A&d)>>i&1) for d in dots]
                assert gam<=cut and sum(subcuts)==(r-1)*cut
                assert sum(pa)==r*A.bit_count()
                assert h_deficit_le(r,Q(A.bit_count(),N),Q(cut,N*r*L))
                links+=1
            for q in [Q(1,2),Q(3,5),Q(4,5),Q(99,100)]:
                m=(q*N).__ceil__()
                z=Q(m,N)
                l=next(i for i in range(r,n+1) if C(i,r)>=m)
                assert Q(l,n)**r>=z and Q(l-r,n-r+1)**r<z
                assert Q(l-2,n)**r<=z
                asym+=1
    stamp("finite H_r boundary cases surveyed via exact max DP",masks)
    stamp("link identities on families",links,"binomial squeezes",asym)
if __name__=='__main__':
    test();stamp("PASS")
