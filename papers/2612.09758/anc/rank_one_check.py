"""Rank one in the proof of Theorem 10. On the complete graph J(n,1) a family of m
vertices has m(n-m) boundary edges, so B = |boundary|/(V r L) = n/(n-1) mu(1-mu),
which is at least H_1(mu) = mu(1-mu). Exact arithmetic, standard library only.
Use python3 -I."""
from fractions import Fraction as Q
from subprocess import check_output
import sys
sys.path.insert(0,'.')
from boundary_check import boundary,data
def stamp(*a):print(check_output(['date','-u','+%T']).decode().strip(),*a,flush=True)
def test():
    families=strict=0
    for n in range(2,15):
        V,idx,adj=data(n,1);N=len(V);L=n-1
        assert N==n
        masks=range(1<<N) if N<=12 else [(1<<m)-1 for m in range(N+1)]
        for A in masks:
            m=A.bit_count();cut=boundary(adj,A)
            assert cut==m*(n-m)
            mu=Q(m,n);B=Q(cut,N*L)
            assert B==Q(n,n-1)*mu*(1-mu)
            q=max(mu,1-mu);H1=q-q*q
            assert H1==mu*(1-mu) and B>=H1
            # Equality B = H_1(mu) holds only for the empty and the full family.
            assert (B==H1)==(m in (0,n))
            strict+=B>H1;families+=1
    stamp("rank one cut, normalization and base inequality on families",families,"strict",strict)
if __name__=='__main__':
    test();stamp("PASS")
