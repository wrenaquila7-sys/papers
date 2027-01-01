"""Charge on at most three colours plus a half-charge at each remaining site."""
import wedge,vertical
from vertical import unit,F,D,isqrt,limit

def certify(m,a,b,k):
    assert a<b<=2000 and a*a>=4000*k
    E=limit(k)
    # leave about .04 E slack for the forest
    z=isqrt(b*b*unit*unit//(8000*k))+1
    reserve=int(8*D(F(z,unit))*unit)-E//25
    assert 0<reserve<m*E
    outside=(m*E-reserve+m-4)//(m-3)
    assert outside>0 and (m-3)*outside+reserve>=m*E
    R=isqrt(10**12-(a*500)**2)+1
    count=vertical.certify(m,k,b,a,reserve)
    print('forest',m,a,b,k,E,reserve,outside,count,flush=True)
    wedge.certify(1000*a,1000*b,R,k,outside=outside)
if __name__=='__main__':
    for a in range(1810,1888,2):
        certify(6,a,a+2,800+54*(a-1800)//100)

