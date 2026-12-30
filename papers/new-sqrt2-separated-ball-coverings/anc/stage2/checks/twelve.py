"""A twelve-fan with all link distances strictly separated and all circumradii one."""
from flint import arb as A,ctx
ctx.prec=160
a=1/A(2).sqrt()
h=A.pi()/12
z=A(61)/100
r=a*h.cos()+(a*a+(a*h.cos())**2-z*z).sqrt()
rim=4*r*r*h.sin()**2+4*z*z
lo=r*r+(a-z)**2
hi=r*r+(a+z)**2
assert 2<lo<hi<4 and 2<rim<4 and r*r>2
print('degree 12 r',r.str(16),'squared lengths',*[x.str(16) for x in (lo,hi,rim,r*r)])
for j in range(2,12):assert ((2*j-1)*h).cos()<h.cos()
print('PASS separated link vertices and empty spheres')
