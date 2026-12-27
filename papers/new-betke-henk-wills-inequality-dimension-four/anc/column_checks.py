"""Controls for projected columns, with interval and solid examples."""
from itertools import product
from math import gcd
from columns import model

def residue(p,t):return tuple(x%t for x in p)

def intervals(q):
    tested=weaker=total=0
    # Pairs of vertical intervals, including rotations and wraparound.
    for l,r,z in product(range(1,2*q+2),range(1,2*q+2),range(q)):
        if min(l,r)>q:continue
        L=set(range(l));R=set(range(z,z+r))
        S={x%q for x in L};T={x%q for x in R}
        common=len(S&T)
        p=len(S|T);m=min(l,q+1);n=min(r,q+1)
        counts=[]
        for k in range(1,q):
            # Integer heights contained in the real interpolated interval.
            lo=-((-k*z)//q)
            hi=((l-1)*(q-k)+(z+r-1)*k)//q
            c=min(q,max(0,hi-lo+1));counts.append(c)
            assert (q-k)*m+k*n-q*c<=2*q-1
            assert m+n<=p+2*(p==q)+c
            weaker+=m+n>p+c
            tested+=1
        if q==5:
            assert 3*(common+sum(counts))>=11*common
            total+=common+sum(counts)<5*common
    assert weaker>0 and (q!=5 or total>0)
    print('q',q,'interval checks',tested,'failures omitting full-base correction',weaker)
    if q==5:print('failures demanding five times the overlap',total)

def assignments(q):
    tested=wrong=high=0
    for extra in range(q-2):
        for b,c in product([1,2,3],repeat=2):
            # A lattice-convex solid. The complete triangular base is present.
            L=q+extra
            C=[(x,y) for x in range(L+1) for y in range(L+1-x)]
            A=[
                (x,y,z) for x,y in C for z in range(1+min(L-x-y+extra, (3*L-b*x-c*y)//2))]
            assert {x[:2] for x in A}==set(C)
            G=sorted({residue(x,q) for x in C})
            classes={residue(x,q) for x in A}
            p=[sum(t[:2]==u for t in classes) for u in G]
            M=model(q,C,C,C,0,q**3,2,1)
            if any(sum(p[i] for i,u in enumerate(G) if (r*u[0]+s*u[1])%q==d)==q*q
                    for r,s,d in product(range(q),repeat=3) if gcd(r,s,q)==1):continue
            for step in [(1,1,1),(-4,1,-1),(3,5,-2),(0,1,0)]:
                order=sorted(A,key=lambda x:(sum(a*b for a,b in zip(x,step)),x))
                first={}
                for x in order:first.setdefault(residue(x,q+1),x)
                y=[sum(t[:2]==u for t in first.values()) for u in sorted(C)]
                z=p+list(map(lambda k:int(k==q),p))+y+[1]*len(C)
                assert len(z)==len(M.obj)
                assert all(l<=t<=h for l,t,h in zip(M.lo,z,M.hi))
                assert all(sum(z[i]*k for i,k in row)<=d for row,d in M.rows)
                assert sum(a*b for a,b in zip(M.obj,z))==len(first)-2*len(classes)
                wrong+=max(y)>q
                high+=any(t>2 for t in y)
                tested+=1
    assert wrong and high
    print('q',q,'solid and order tests',tested,'failures capping site marks at q',wrong)

if __name__=='__main__':
    for q in (4,5):
        intervals(q)
        assignments(q)
