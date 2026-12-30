"""Elementary arithmetic in the A <= .012 proof of a0 >= .45 t for a short gap."""
from flint import arb as R,ctx
ctx.prec=140
pi=R.pi()
a=R(12)/1000
b=(3-a)/2
d=a*b*b
alpha=((2*a-b)/(2*a+b)).acos()
beta=((1-alpha.cos())/2).acos()
db=pi*5*R(5).sqrt()/24
mu=db*(R(5)/12+25/(4*pi)*(1-2/R(3).sqrt()))
s=(R(27).sqrt()/(4*d.sqrt())*(2*alpha+4*beta-2*pi)-db)/mu
coef=(s-2*pi*(a/2).sqrt())*(R(27).sqrt()/8)*(2-R('0.508'))/R(2).sqrt()*(1-R('.3')**2/6)
print('s',s,'coefficient',coef)
assert s>R('1.17') and coef>R('.45')
