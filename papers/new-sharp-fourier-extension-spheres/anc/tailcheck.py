"""Propagation from s to s+2, in dimensions 8 through 39."""
from cert import *
assert __debug__
def check(d):
    n=A(d)/2
    v=n-1
    B=n+1
    assert B<v+R('1.855')*v.root(3)
    P=tail(d,B)
    C=1-1/(2*A(d))
    assert P<R('.19')
    # mass beyond first zero divided by total, ignore power-integral denominator >= 1
    T=d*B**d
    s=2*d
    assert (d-1)*s/2-d>1
    assert (P/C).log()+1/A(s)<0
    ratio=s/A(d)*T*(P/C)**s
    assert ratio<1/A(20)
    return P,ratio

if __name__=='__main__':
    for d in range(8,40):
        print(d,*map(pr,check(d)))
    # trace test control: direct rigorous upper ratio below the target
    s=6
    X=Sphere(20,F(1,8),0,50)
    U=X.integrals(s+2)[1]/X.integrals(s)[0]
    assert U<(s+1)/R(s+40)
    print('REFUSE trace at d=20,s=6',pr(U),'<',pr(R(s+1)/(s+40)))
    print('PROPAGATION PASS')
