"""Replace the two auxiliary complete fans for t0 <= .001 by two nonconsecutive distances."""
from flint import arb as A,ctx
ctx.prec=160
t=A('.001')
R=A('.00072')
u=1/A(2).sqrt()
M=A(1);D=A(0)
for i in range(8):
    r=(2-(M-D)**2).sqrt()
    s=u+(1-D**2).sqrt()
    H=(2-(s-r)**2-s*s*t*t).sqrt()
    M=1/H;D=H-u
assert 2+4*u*D>4-4*R*R
assert M<u+A('.0000005') and D>u-A('.000001')
l=A('1.4142135');h=A('1.414215')
assert l<(2-(M-D)**2).sqrt() and u+(1-D**2).sqrt()<h
assert 1+u<A('1.708')
# Difference Q_far + L_far^2 - Q_near - L_near^2, positive part.
delta=(h*h-l*l)+(u*u-D*D)+2*A('1.708')*(h-l+h*t)+4*u*(M-D)
total=4*R+2*R**2+delta
print('r lower',l.str(12),'r upper',h.str(12),'extra at most',delta.str(12),'opposite excess at most',total.str(12))
assert total<A('.0078')<A('16.1')*R
assert 4*R+2*R**2<A('4.01')*R
# The optional unmarked allocation in ALLOCATION.
R=A('.026')
assert 1-2*A('1.499')/3 < R*R
assert 1-(2-5*R**2)/(2*(1+R)**2) < A('.052') < A('1.51').cos()
assert 2+3*A('1.51') > 2*A.pi()
print('PASS two-distance comparison and degree-three trigger')
