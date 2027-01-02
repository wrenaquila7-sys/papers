"""Exact coefficient checks for the cubic and clipped potential of Section S10 of the supplement."""
from fractions import Fraction as F
from math import comb
from itertools import product
class Poly(dict):
    def __add__(a,b):
        if not isinstance(b,dict):b={(0,0):b}
        z=Poly(a)
        for k,v in b.items():z[k]=z.get(k,0)+v
        return z
    __radd__=__add__
    def __neg__(a):return a*(-1)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,dict):b={(0,0):b}
        z=Poly()
        for (i,j),v in a.items():
            for (k,l),u in b.items():
                e=i+k,j+l;z[e]=z.get(e,0)+v*u
        return z
    __rmul__=__mul__
    def __pow__(a,n):
        z=Poly({(0,0):1})
        for i in range(n):z=z*a
        return z
    def __truediv__(a,b):return a*F(1,b)
X=Poly({(1,0):1});Y=Poly({(0,1):1})
p=(3+X)/12;c=(2-3*p)/4
def check(z,level=0):
    p=max(i for (i,j) in z);q=max(j for (i,j) in z)
    m=p+level;n=q+level
    a={(i,j):sum(t*F(comb(i,u)*comb(j,v),comb(m,u)*comb(n,v)) for (u,v),t in z.items() if u<=i and v<=j)
        for i in range(m+1) for j in range(n+1)}
    w=min(a.values())
    print('degree',m,n,'min',w,'at',[k for k in a if a[k]==w][:6])
    assert w>=0
    return a
def D(u,v):
    B=1+p*(3-4*u-2*v)
    a=v*(1-p*(2*u+v));b=u*(1+p*(2*v+u))
    return 4*c*B*(1-b*B)-(a+c*B**2)**2
H=1+p*(3-2*Y)
check(2-Y*(1-p*Y)*H-c*H**3)
check(D(0,Y))
for q in (D(3*Y/4,0),D((3+Y)/4,0)):
    data=check(q)
    assert all(v>0 or i==6 for (i,j),v in data.items())
assert check(D(Y/2,1-Y/2))[0,0]>0
assert check(D((1+Y)/2,(1-Y)/2))[0,4]>0
print("EXACT no further zeros with p<1/3")
