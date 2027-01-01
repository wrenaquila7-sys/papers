from wedge import cos,T,limit,F,unit,isqrt,D
import sys
# coefficients in units 1/10^5
def price(a,b):
    h=(a+b)//2
    pts=[(1270,320),(1625,320),(1650,305),(1675,281),
         (1700,263),(1725,247),(1750,233),(1775,219),(1800,201),
         (1825,185),(1850,175),(1890,153)]
    for (l,x),(u,y) in zip(pts,pts[1:]):
        if l<=h<=u:
            A=1000*(x*(u-h)+y*(h-l))//(u-l)
            A-=A%4
            diff=3700
            return A,(A-100000)//4+diff,(A-100000)//4-diff
    raise ValueError()
def row(a,b):
    k=930
    def self_charge(x,upper):
        z=isqrt(x*x*unit*unit//(4000*k))
        return int(2*D(F(z+(0 if upper else 1),unit))*unit)+(1 if upper else 0)
    E=limit(k)-self_charge(b,False)
    assert E>0
    A,B,C=price(a,b)
    print(a,b,E,self_charge(a,True),A,B,C)
if __name__=='__main__':
    assert limit(930)<2*D(F(isqrt(1270**2*unit**2//(4000*930))+1,unit))*unit
    print(T)
    for j in range(T+1):print(*cos(j))
    if len(sys.argv)>1:
        for first in sys.argv[1:]:
            a,b=map(int,first.split(','))
            row(a,b)
    else:
        a=1270
        for e,d in [(1430,10),(1600,5),(1650,2),(1830,1),(1888,2)]:
            for x in range(a,e,d):
                row(x,min(e,x+d))
            a=e

