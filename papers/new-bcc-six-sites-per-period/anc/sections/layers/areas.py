from fractions import Fraction as F
from math import factorial
bounds=[0]*3+[12991,20000]
for n in range(5,22):
    u=F(710,113*n)
    y=sum((-1)**j*u**(2*j+1)/factorial(2*j+1) for j in range(9))
    v=5000*n*y
    bounds.append(1+(v.numerator//v.denominator))
for i in range(4,21):
    assert bounds[i]-bounds[i-1]>=bounds[i+1]-bounds[i]>0
print('constexpr long long f[] = {'+','.join(map(str,bounds))+'};')
