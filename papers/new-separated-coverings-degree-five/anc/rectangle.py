"""Arb checks for the rectangle obstruction, with the actual link vertices."""
from flint import arb as R,ctx
ctx.prec=144
pi=R.pi()
r=(R(1)/3).acos()
dB=5*R(5).sqrt()*pi/24
V=16/(15*R(5).sqrt())
U=8/(9*R(3).sqrt())
reg=2*(6*r-2*pi)/(3*U)
cap=(U*reg+30*V*dB)/(U+30*V)
S=R(8)/15
print('distance',S.sqrt(),'density',dB,'regular',reg,'cap',cap)
assert cap<dB and 0<(2*pi-r)/5<pi/3
def finish(name,b2,l2,z2,t,rnew):
    # t is the old gap, lambda the new gap. Work at the limit.
    L=(2*pi-t)/5
    ell=l2.sqrt()
    p=(l2+z2-b2)/(2*ell)
    q=(rnew*rnew-b2)/(2*rnew)
    assert p>0 and q>0
    # All new distances.
    assert b2+rnew*rnew>S
    assert 2*rnew*rnew*(1-L.cos())>S
    assert l2+z2+rnew*rnew-2*ell*rnew*L.cos()>S
    # Old rays are 0,-t. New rays are j L, 1 <= j <= 4.
    # At t=0 exclude the duplicate limiting ray from the join out of 0.
    new=[L*j for j in range(1,5)]
    old=[R(0),-t]
    def check(x,y,oldtest,newtest,rad=True):
        if rad:assert b2+x*x+y*y<1
        for a in oldtest:assert x*a.cos()+y*a.sin()<p
        for a in newtest:assert x*a.cos()+y*a.sin()<q
        return b2+x*x+y*y
    check(p,-p*(t/2).tan(),[],new,False)
    y=(q-p*L.cos())/L.sin()
    assert y>0
    a=check(p,y,[] if t==0 else old[1:],new[1:])
    v=q/(L/2).cos()
    for j in range(3):
        theta=(R(j)+R('1.5'))*L
        b=check(v*theta.cos(),v*theta.sin(),old,new[:j]+new[j+2:])
    print(name,'p, q',p,q,'new squared radii',a,b)
finish('short',R(2)/15,R(8)/3,R(2)/15,R(0),R('1.35'))
finish('long',R(2)/3,R(8)/15,R(2)/3,R(0),R('1.21'))
finish('Q',R(3)/5,R(32)/15,R(1)/15,pi/3,R('1.34'))
finish('regular',R(2)/3,R(2),R(0),r,R('1.34'))
