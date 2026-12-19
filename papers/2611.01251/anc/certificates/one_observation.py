"""Exact upper integrals of the four- and five-coordinate free volumes."""
from fractions import Fraction as F
from math import factorial

def upper_volume(k,alpha,cells=2048):
    minimum=max(F(0),((k-1)*alpha-1)/(k-2))
    maximum=F(1,k)
    if minimum>=maximum:return F(0)
    mid=alpha/2
    points=sorted({minimum,maximum,max(minimum,min(maximum,mid))})
    unit=10**14
    ans=0
    for low,high in zip(points,points[1:]):
        step=(high-low)/cells
        for j in range(cells):
            l=low+j*step;h=l+step
            if high<=mid:
                b=alpha-h
                br=1-(k-2)*alpha+(k-3)*l
                if (k-1)*alpha==1:
                    numerator=(k-2)**(k-2)*h**(k-3)
                else:
                    assert l>0
                    numerator=(1-(k-1)*alpha+(k-2)*h)**(k-2)/l
                maj=numerator/(b**(k-2)*br)
            else:
                assert l>=mid
                r=1-k*l
                maj=r**(k-2)/(l**(k-1)*(1-(k-1)*h))
            ans+=-((-maj*step*unit)//1)
    return F(ans,unit*factorial(k-1)*factorial(k-2))

if __name__=='__main__':
    for alpha in (F(1,3),F(7,20),F(13,36),F(3,8),F(2,5),F(9,20)):
        u4,u5=(upper_volume(k,alpha) for k in (4,5))
        deficit=2*u4+4*u5
        print('alpha',alpha,'four upper',u4,float(u4),'five upper',u5,float(u5))
        print('relative missing prime mass at most',deficit,float(deficit),'remaining at least',float(1-deficit),flush=True)
