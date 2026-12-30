"""Numerical comparisons for the five-fan domain, with directed Arb bounds."""
from flint import arb as A,ctx
ctx.prec=160
pi=A.pi()
s=A(3).sqrt()
mu=(9-3*s)/(13-3*s)
L=2*mu.sqrt()
print('m*',mu,'L*',L,'T*',3*mu/2)
assert A('.4874')<mu<A('.4875')
m=A('.4874')
v=3-4*m
assert v<A('1.051') and m*v*v<A('.539') and 2*m*v<A('1.026')
assert (2-v*v)/(4-v*v)>A('.308')
assert 1-A('.0252')/A('.461')>A('.945')
assert (4*m*(1-m)-A('.539')).sqrt()>A('.678')
assert (m-A('1.026')*A('.0252')/A('.461'))/(2*(A('.0252')/2).sqrt())>A('1.91')
assert A('1.026')*(1-(A('.945')+A('.308'))/2)/A('.678')<A('.567')
a=(2*m).sqrt()
assert a>A('.987') and (1-2*m).sqrt()<A('.159') and (4*m-1).sqrt()>A('.9744')
assert (A('.159')*A('1.159')+A('.0252'))/a<A('.213')
assert (pi+A('.0015'))/4<A('.786')
assert A('.185')**2+A('.426')**2+2*A('1.159')**2*(1-A('.786').cos())<4*m
assert (A('.7')**2-A('1.715')*A('.715')*A('.0015')).sqrt()>A('.698')
assert A('1.715')*A('.715')/A('1.398')<A('.88')
assert (A('1.4')**2-3*A('.0015')**2).sqrt()-2*A('.88')*A('.0015')>A('1.397')
def widths(m):
    c=(m/(1-m)).sqrt()
    return c.acos(),(c/s).acos()
h,H=widths(A('1.397')**2/4)
print('remaining half-angle',pi-h-3*H)
assert h+3*H<pi-A('.006')
assert A('.96')*A('.0015').sin()>A('.0014')
assert 25*A(5).sqrt()/27<A('2.08')
assert A('.0014')/A('2.08')>A('.00067')
h,H=widths(mu)
assert A('.22')<h<A('.23') and A('.97')<H<A('.98')
assert (h+H).cos()<1/s and s*H.sin()>1
print('h,H at equality',h,H)
