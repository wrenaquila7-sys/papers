"""The bound n psi(c_0) of the paper against the simplex bound Psi_*(s): for each n given, a proof in ball arithmetic that
        n psi(c_0) > 0.9904 Psi_*(s)     for every real s = sin^2 r with 1/2 <= s <= 1 - 1/n,
where c_0 is the root of h(c) = n cos^2(r) ell(c).

  python3 -I -B ratio.py 3 50      first and last n (needs python-flint; about two minutes for 3, ..., 50)

Method.  The interval is parametrised by the root c >= 0.  The inner product a = c/(n H(c) - (n-1) c) of the regular simplex,
the bound n psi(c) and Psi_* all increase with c.  Starting from [0, c_max], where a(c_max) > (n-2)/(2(n-1)) (that is s < 1/2)
is checked on balls, an interval [l, r] of c is accepted if 10000 n psi(l) > 9904 Psi_*(a(r)) holds on balls, and bisected
otherwise.  Psi_* = N/Q_0 is computed from the differential relation in the proof of the lemma on regular simplices (Taylor
series in a around a chain of centres starting at a = 0, with Cauchy bounds for the tails), as in stdlib/orth.py.
One line PASS .9904 n ... is printed for each n.  A failed check raises an AssertionError.  Do not run with python -O.
The numbers after "smallest sampled ratio" are floating point diagnostics.
"""
from fractions import Fraction as F
import sys, math
from flint import arb as A, arb_poly as Poly, arb_series as Jet, ctx
assert __debug__ and ctx.threads==1
def ball(x):
    return A(x.numerator)/x.denominator
def disk(z):
    return (-z).union(z)
class Chain:
    def __init__(self,n,J):
        self.n=n
        self.J=J
        self.places=[]
        vals={k:(A(1)/2**k,A(2*k)/2**k) for k in range(n%2,n+1,2)}
        c=F(0)
        while c<=F(1,2):
            R=F(4,5)*min(c+F(1,n-1),1-c)
            axis=Jet([ball(c),ball(R)])
            # Normalize so that |z|<=1 is a disk free of singularities.
            j0=n%2
            jets=[Jet([v]) for v in vals[j0]]
            norms=[v.abs_upper() for v in vals[j0]]
            pol={j0:([Poly(v.coeffs()) for v in jets],norms)}
            for k in range(j0+2,n+1,2):
                slopes=(k-2,k-1,k-3)
                x,y,z=[1+i*axis for i in slopes]
                d,e,f=[ball(1+i*c-abs(i)*R) for i in slopes]
                assert min(d,e,f)>0
                p=ball(R*k*(k-1)/4)/A.pi()
                rate=(-p)/(x*(y*z).sqrt())
                bound=p/(d*(e*f).sqrt())
                jets=[v+(rate*w).integral() for v,w in zip(vals[k],jets)]
                assert all(v.prec>=J+1 and len(v.coeffs())<=J+1 for v in jets)
                norms=[(v.abs_upper()+bound*w).upper() for v,w in zip(vals[k],norms)]
                pol[k]=([Poly(v.coeffs()) for v in jets],norms)
            self.places.append((float(c),float(R),ball(c),ball(R),pol[n]))
            c+=R/4
            if c<=F(1,2):
                vals={k:self.evaluate(values,A(1)/4) for k,values in pol.items()}
    def evaluate(self,values,z):
        polys,norms=values
        rho=z.abs_upper()
        assert rho<A(3)/10
        err=rho**(self.J+1)/(1-rho)
        return tuple(p(z)+disk((M*err).upper()) for p,M in zip(polys,norms))
    def at(self,a):
        x=float(a)
        _,_,c,R,p=min(self.places,key=lambda u:abs(x-u[0])/u[1])
        q,m=self.evaluate(p,(a-c)/R)
        assert q>0 and m>0
        return q,m

def check(n):
    J=max(90,4*n+30)
    ctx.prec=max(300,3*J+50)
    ctx.cap=J+1
    tab=Chain(n,J)
    omega=A.pi().sqrt()*(A(n-1)/2).gamma()/(A(n)/2).gamma()
    def scalar(t):
        c=ball(t)
        b=(1-c*c).sqrt()
        u,v=c.acos(),1-c
        bp=A(1)
        for i in range(2,n):
            bp=bp*b
            u,v=v,((i-1)*u-c*bp)/i
        H=bp*b*b/(n*v)
        # a = (n lambda - 1)/(n-1), lambda=h/(n ell)
        a=c/(n*H-(n-1)*c)
        return n*omega/u,a
    target=ball(F(n-2,2*(n-1)))
    lo,hi=F(0),F(3,4)
    assert scalar(hi)[1]>target
    for _ in range(12):
        mid=(lo+hi)/2
        if scalar(mid)[1]>target: hi=mid
        else: lo=mid
    assert target<scalar(hi)[1]<A(1)/2
    def point(t):
        B,a=scalar(t)
        q,m=tab.at(a)
        return B,m/q
    right=point(hi)
    stack=[(F(0),hi,(A(2*n),A(2*n)),right)]
    passed=0
    observed=(1,None)
    while stack:
        l,r,L,U=stack.pop()
        if 10000*L[0]>9904*U[1]:
            passed+=1
            observed=min(observed,(float(U[0]/U[1]),float(r)))
            continue
        assert r-l>F(1,2**32),(n,l,r,L,U)
        mid=(l+r)/2
        z=point(mid)
        stack.extend(((l,mid,L,z),(mid,r,z,U)))
    print('PASS .9904',n,'J',J,'c up to',hi,'leaves',passed,'smallest sampled ratio (diagnostic)',observed)
if __name__=='__main__':
    start,end=map(int,sys.argv[1:3])
    for n in range(start,end+1): check(n)
