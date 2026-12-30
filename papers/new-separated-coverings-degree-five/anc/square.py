"""Arb checks for the angular obstruction, with the fan completions."""
from flint import arb as A, ctx
ctx.prec = 150
pi=A.pi()
a=(A(5)/7).sqrt()
L=2*a
R=A(2).sqrt()*a
u=(A(1)/4).acos()
Omega=2*(2*pi/3+4*u-2*pi)
V=16*(A(3)/7).sqrt()/21
print('distance',R,'angle',u,'cap',Omega/(3*V))
assert A('1.4484220')<Omega/(3*V)<A('1.4484221')
assert pi/3<u<pi/2
def norm(p):return sum(x*x for x in p)
def diff(p,q):return [x-y for x,y in zip(p,q)]
def dot(p,q):return sum(x*y for x,y in zip(p,q))
def fan(x,y,z,b,c,square=False):
    # Axis has half-length a. C and D=(x,-y,-z) are on the positive-x side.
    # Neighbours on the other side are (-b,+-c,0).
    C=(x,y,z);D=(x,-y,-z);E=(-b,c,A(0));F=(-b,-c,A(0))
    def f(p):return (norm(p)-a*a)/2
    m=f(E)/b
    assert m>0 and m*m+a*a<1
    assert -m*x<f(C) or square
    assert norm(E)+a*a>R*R and norm(diff(E,F))>R*R
    assert min(norm(diff(C,E)),norm(diff(C,F)),norm(diff(D,E)),norm(diff(D,F)))>R*R
    if square:
        assert a*a+m*m<1
        print('square diagonal, limiting centre distance from axis',m)
        return
    i=(f(C)*c-f(E)*y)/(x*c+y*b)
    j=(f(E)*x+f(C)*b)/(x*c+y*b)
    assert i*i+j*j+a*a<1 and j>0
    assert dot((i,j,A(0)),D)<f(D) and dot((i,j,A(0)),F)<f(F)
    print('E long, squared radii',a*a+i*i+j*j,a*a+m*m)
fan((A(8)/7).sqrt(),(A(24)/35).sqrt(),1/A(35).sqrt(),A('.60'),A('.75'))
fan(A(0),a,A(0),A('1.19'),A('.68'),True)
co=(2*pi/5).cos()
assert A('.30')<co<A('.31')
p=R/2
q=3*R/8
j=(q-p*co)/(2*pi/5).sin()
assert A(0)<j<p/2
assert p*p+j*j+(R/2)**2<1
assert (q/(pi/5).cos())**2+(R/2)**2<1
assert p*co<q and 2*R*R*(1-co)>R*R
print('square side, limiting squared radii', p*p+j*j+(R/2)**2, (q/(pi/5).cos())**2+(R/2)**2)
