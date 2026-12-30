"""Scalar comparisons in ANGLE. Bracket the angular cutoffs."""
from flint import arb as R,ctx
ctx.prec=192
u=1/R(2).sqrt()
r=R(9)/20
a=(1-r*r).sqrt()
W=r*u/a
A=u+r
D=(u*u-W*W).sqrt()
B=r+W*W/u
assert A*B-D*D<R('.356')
assert u*(A-B)>R('.373')
assert (A/D-D/A)*u/(1+D)>R('.599')>1-2*r*r
print('at rho=9/20',*(x.str(18) for x in [A*B-D*D,u*(A-B),(A/D-D/A)*u/(1+D)]))
def value(a,n,odd):
    r=(1-a*a).sqrt()
    A=u+r
    W=r*u/a
    D=(u*u-W*W).sqrt()
    if odd:assert r<R({5:'.45',7:'.52'}[n])
    return 2*((n-odd)*(D/A).atan()+odd*(u/A).atan()-R.pi())
for n,odd,lo in [(5,0,971560046047),(5,1,970382187237),(6,0,917784952596),(7,0,867856151886),(7,1,859078464138),(8,0,830122612777)]:
    lower=R(lo)/10**12
    upper=R(lo+1)/10**12
    assert value(lower,n,odd)<0<value(upper,n,odd)
    print('PASS',n,'odd improvement' if odd else 'single wedge','root between',lo,'and',lo+1,'in 1e-12 units')
    if n==6:
        # Nonconsecutive rim points, two and three gaps apart.
        r=(1-upper**2).sqrt()
        assert 3*(u+r)**2>2
r=R('.52')
W=r*u/(1-r*r).sqrt()
A=u+r
w=2*W/3
B=r+w*w/u
assert A*B-(u*u-w*w)<R('.364') and u*(A-B)>R('.417')
assert (u*u-W*W).sqrt()>R('.56') and r+W*W/u<R('.783')
v=u+R('.45')
assert 2*v*u/(v+u)>R('.877')
assert (1-R('.45')**2)/(4*u*R('.56')**3)<R('1.61')
assert A/(u*(A*A+u*u))>R('.85')
print('PASS degree seven chord comparisons')
