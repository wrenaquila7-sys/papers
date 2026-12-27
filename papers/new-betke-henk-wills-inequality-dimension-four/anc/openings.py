"""The planar row tests and two-lift shear bounds."""
from math import gcd
from itertools import product

def shear(q):
    # Two lifts. Possible lattice points in the projection
    # for given end points. Supports need not be jointly attainable.
    def fits(a,b):
        y,x=a;z,u=b
        if z==y:return True
        if y>z:return fits(b,a)
        return all(0<(z-t)*x+(t-y)*u<3*(z-y) for t in (0,q) if y<=t<=z)
    n=0
    for l,r in product(range(1,q),repeat=2):
        if l+r<q:continue
        for x,y in product(range(-2,6),repeat=2):
            A=(-l,x);B=(q+r,y)
            if not fits(A,B):continue
            n+=1
            def ok(z):return fits(A,z) and fits(z,B)
            # For internal points the feasible x always contains the
            # linear interpolant in (0,3). Check the two outer cutoffs.
            assert not any(ok((i,u)) for i in range(1,q) for u in [-3,6])
            D={a:{i%q for i in range(-l,q+1+r) if ok((i,a))} for a in range(-2,6)}
            if q==6:assert not any(D[i]&D[i+q] for i in range(-2,6-q))
    return n


def rows(q):
    for A in range(2,q):
        for B in range(2,q+2-A):
            d=A+B-1
            for x,y in product(range(q),repeat=2):
                if gcd(x,y,q)!=1:continue
                a=[0]*q
                for i,j in product(range(1,A),range(1,B)):a[(x*i+y*j)%q]+=1
                assert max(a)<=d-1
                if q<=9:assert sorted(a)[-2]<d-1
if __name__=='__main__':
    for q in range(4,18):rows(q)
    print('rectangle rows 4 to 17 passed')
    for q in (6,7):print(q,'two lifts, endpoint pairs',shear(q))
