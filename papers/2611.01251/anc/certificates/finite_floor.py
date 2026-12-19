"""Exact midpoint-strip bound at floor 1/36 using the certified Buchstab majorant."""
from fractions import Fraction as F
from math import factorial
eta=F(1,36)
omega=F(5616,10000)
for numerator in (25,26,27,28,29,30,31):
    alpha=F(numerator,72)
    h=F(1,2)-alpha
    assert alpha/eta>=6
    upper=(h/eta)**2*omega*(omega+2*eta/F(factorial(17)))/4
    print('alpha',alpha,'deficit upper',upper,'remaining lower',float(1-upper))
    if numerator==29:
        assert 1-upper>F(1,30)
