"""Arb checks for the even-valence gap bounds. All displayed inequalities are strict."""
from flint import arb as A,ctx
ctx.prec=120
pi=A.pi()
def d(t):return A(t)/10**6
def row(t,h,H,M,D,B,m):
    t,H,M,D,B,m=map(d,(t,H,M,D,B,m))
    u=d(707107)
    assert 1/A(2).sqrt()<u
    a=A(1);b=A(0)
    for _ in range(h):
        r=(2-(a-b)*(a-b)).sqrt();s=u+(1-b*b).sqrt()
        v=(2-(s-r)**2-s*s*t*t).sqrt()
        a=1/v;b=v-u
    assert H<v and a<M and b>D
    assert (1/(1-M*M).sqrt()).atan()<m
    assert A('.5')+H/(2*A(2).sqrt())>(B/2).cos()
    assert H>2*M*A('.5') # H > 2 a rho^2
    print('gap',t.str(5),'iterations',h,'lower height difference',H.str(8),'upper axis',M.str(8),
          'width sum bound',B.str(5),'individual cap',m.str(5))
row(190000,3,1385700,721700,678500,286000,966000)
row(100000,3,1406700,710900,699500,150000,960000)
row(20000,3,1413870,707280,706760,32000,956000)
assert A('.19')+A('.286')+4*A('.966')<2*pi
assert 2*A('.1')+2*A('.15')+6*A('.96')<2*pi
assert A('.02')+A('.19')+A('.032')+A('.286')+6*A('.956')<2*pi
assert pi-A('.032')-3*A('.956')>A('.241')
R=A('.142')
assert A(1)-((2-5*R*R)/(2*(1+R)**2))<A('1.29').cos()
assert 2*pi-3*A('1.29')<pi-A('.26')
R=A(1)/20000
assert 1-((2-5*R*R)/(2*(1+R)**2))<(A(1)/6000).sin()
assert A('.707')*A('1.4')**2*A('.1').sin()>A('.138')
assert A('.707')*A('1.4')**2*A('.19').sin()>A('.25')
assert A('.26').sin()>A('.25')
M=A('.70728');D=A('.70676');u=A('.707107')
assert A('.5')+D/A(2).sqrt()>A('.023').cos()
assert (2-(M-D)**2).sqrt()>A('1.4142')
assert u+(1-D**2).sqrt()<A('1.415')
b=A('1.415')**2+u**2+3*M*M-4+2*A('1.708')*(2*u-A('1.4142')+A('1.415')*A('.023'))+2*u*(M-D)
assert b<A('.12')
print('adjacent contact excess upper bound',b.str(12))
