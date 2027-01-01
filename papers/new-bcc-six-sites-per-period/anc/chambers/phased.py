from clip import cos,T,limit,F,unit,isqrt,D
import sys
def price(a,b):
    pts=[(1270,320,285),(1550,320,305),(1600,320,333),
         (1625,320,342),(1650,302,338),(1675,284,335),(1700,267,334),
         (1725,247,327),(1750,230,326),(1775,213,325),(1800,201,334),
         (1825,185,337),(1850,173,350),(1890,153,370)]
    for (l,x,v),(u,y,t) in zip(pts,pts[1:]):
        if 100*l<=a+b<=100*u:
            f=F(a+b-100*l,100*(u-l))
            A=4*int(250*((1-f)*x+f*y))
            d=int(10*((1-f)*v+f*t))
            return A,(A-100000)//4+d,(A-100000)//4-2*d
    raise ValueError()
def row(a,b):
    k=930
    def self_charge(x,upper):
        z=isqrt(x*x*unit*unit//(10000000*k))
        return int(2*D(F(z+(0 if upper else 1),unit))*unit)+(1 if upper else 0)
    E=limit(k)-self_charge(b,False)
    assert E>0
    A,B,C=price(a,b)
    print(a,b,E,self_charge(a,True),A,B,C)
if __name__=='__main__':
    print(T)
    for j in range(T+1):print(*cos(j))
    if len(sys.argv)>1:
        for first in sys.argv[1:]:
            a,b=map(int,first.split(','))
            row(a,b)
    else:
        a=1270*50
        for e,d in [(1430,500),(1600,250),(1650,100),(1700,50),(1800,25),(1830,50),(1888,100)]:
            for x in range(a,50*e,d):row(x,min(50*e,x+d))
            a=50*e
