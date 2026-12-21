"""Elementary exact rational identities in the comparison and lens bounds."""
if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
from fractions import Fraction as Q
from pathlib import Path
import re

# Read the actual interval inputs, before any rounding. Accept only
# positive decimal integer literals, with no octal prefix, in I(n)/d.
header=Path(__file__).with_name("bounds.h").read_text(encoding="ascii")
def shared(name, value):
    declaration=rf"^const I {name}=I\(([1-9][0-9]*)\)/([1-9][0-9]*);$"
    matches=re.findall(declaration,header,re.MULTILINE)
    assert len(matches)==1, f"expected one rational declaration of {name} in bounds.h"
    n,d=map(int,matches[0])
    assert max(n,d)<2**31
    actual=Q(n,d)
    assert actual==value, f"rational mismatch for {name}: bounds.h {actual}, identities.py {value}"
    return value

a=shared("a",Q(4,3))
b=shared("b",Q(3,2))
C=shared("capCurve",Q(49,50))
aLoss=shared("aLoss",Q(29,20))
bLoss=shared("bLoss",Q(73,50))
cLoss=shared("cLoss",Q(16,5))
integralA=shared("integralA",Q(1,15))
integralB=shared("integralB",Q(2,45))
taylorMass=shared("taylorMass",Q(1,2))
meanFloor=shared("meanFloor",Q(63,100))
marginFloor=shared("marginFloor",Q(5,8))
z120=shared("z120",Q(103,8192))
print("shared rational constants PASS")

# Polynomials of degree at most five. The three differences are
# nonnegative on [0,1] by their factorizations. In the middle estimate
# d^3*(1/3-d^2/5) increases because its derivative is d^2*(1-d^2).
for i in range(6):
    v=Q(i,5)
    assert 1-v**5-(1-v**2)==v**2*(1-v)*(1+v+v*v)
    assert 2-5*v**3+3*v**5-2*(1-v*v)**2==v**2*(1-v)**2*(3*v+4)
    assert 1-v*v-2*v*(1-v)==(1-v)**2
    # Relative positions of R <= y <= s <= b, with v=(s-y)/(b-y).
    for j in (0,1):
        y=Q(j)
        assert y+v*(1-y)-v==y*(1-v)
# Exceptional triangle, M(t)=max(3t-1/4,3t/2), t=1-s.
assert 1-b/2==Q(1,4) and 3*Q(1,6)-Q(1,4)==Q(3,2)*Q(1,6)
assert b-a==Q(1,6) and 1/(b-1)==2
assert Q(3,2)*a==2 and Q(1,2)/(2*(1-b/2))==1
# Closing estimates in the tetrahedron comparison, independent of the
# outward binary enclosures. Retain the linear weight in Taylor's formula.
m=integralB*a*C/(b-a)**2-bLoss
g=integralA*C/(b-a)**2-taylorMass*aLoss+m/b-cLoss/b**2
assert m==Q(473,750)>meanFloor and g==Q(5627,9000)>marginFloor
# Bounds for the quadratic minorant up to 7/32.
z=Q(7,32)
assert (1-z)/2>2*z-z*z and z*z/(1-z)<1-3*z
assert z*z<(1-z*z)*(1-z)**2
assert (1+z)**2<4*(1-z)**2*(1-z*z)
assert Q(21,20)*Q(15,16)**2<1
# Degree-17 minorant: upper bound for the parameter, sign below the
# support, slack on the active interval.
z=z120
assert z<Q(1,64) and z/(1-10*z)<Q(1,50)
assert 1/(1-10*z)<2*Q(99,100)
assert Q(9,20)>Q(19,20)*z*34
# The two rational bounds on pi via Machin's identity.
def at(q,n):
    return sum((-1)**k*q**(2*k+1)/(2*k+1) for k in range(n))
lo,hi=Q(1,5),Q(1,239)
assert Q(3141592653,10**9)<16*at(lo,10)-4*at(hi,11)
assert 16*at(lo,11)-4*at(hi,10)<Q(3141592654,10**9)
print("elementary identities PASS")
