from fractions import Fraction as F
from math import factorial
S=100000
z=[]
def ceil(f):
    return -(-f.numerator//f.denominator)
for k in range(251):
    a=F(k,160)
    c=sum((-1)**j*a**(2*j)/factorial(2*j) for j in range(11))
    d=c-a**22/factorial(22)
    s=sum((-1)**j*a**(2*j+1)/factorial(2*j+1) for j in range(11))
    b=ceil((s-a*d)*S/2)
    w=ceil(F(355,113)*c*10000)
    assert d>0
    assert (1-d)**2*S<=2*b
    if z:assert z[-1][0]<=b and z[-1][1]>=w
    z.append((b,w))
print('constexpr long long tangent[][2]={')
for b,w in z:print('{%d,%d},'%(b,w))
print('};')
