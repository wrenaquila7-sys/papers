"""Three central colours plus four sites with weighted azimuth sectors."""
import wedge,vertical
from vertical import unit,F,D,isqrt,limit

def certify(a,b):
    assert 1770<=a<b<=1888
    k=a*a//4000
    E=limit(k)
    z=isqrt(b*b*unit*unit//(8000*k))+1
    reserve=int(8*D(F(z,unit))*unit)-E//50
    assert 0<reserve<7*E
    R=isqrt(10**12-(a*500)**2)+1
    count=vertical.certify(7,k,b,a,reserve)
    p=[195,273,360,460,580,705,843,918,940,960,980,1000,1015]
    s=[62,51,40,30,20,10,5,1,0,0,0,0,0]
    i,j=divmod(a-1770,10)
    def interp(arr):
        return (arr[i]*(10-j)+arr[i+1]*j)//10
    A=F(interp(p),1000)
    B1=F(interp(s),10000)
    B2=(A-F(7*E-reserve,4*E))/6-B1
    assert B2>=B1>=0 and reserve+4*E*(A-6*(B1+B2))==7*E
    print('forest',a,b,k,E,reserve,count,A,B1,B2,flush=True)
    wedge.certify(1000*a,1000*b,R,k,prices=(A,B2,B1))

if __name__=='__main__':
    for a in range(1770,1888,2):certify(a,a+2)

