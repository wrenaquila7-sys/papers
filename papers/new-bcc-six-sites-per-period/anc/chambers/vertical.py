"""Forest comparison at a missing vertical edge."""
from fractions import Fraction as F
from math import isqrt, factorial

unit=10**10
N=1<<20

def floor_sqrt(x,p):
    return isqrt(int(x*p*p))

def D(t):
    return max(0,1-t)**3*(3*t**2+9*t+8)/40

def limit(k,dens=F(1463504,1000000)):
    a=F(k,1000)
    t=F(1230959417,10**9)
    assert sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(10))>F(1,3)
    d=D(F(floor_sqrt(F(2,3)/a,unit),unit))
    assert 12*F(2,5)>24*d
    num=F(2,5)*(12*t-4*F(355,113))-24*t*d
    z=num*F(floor_sqrt(F(27),unit),8*unit)
    assert 24*dens>5*F(floor_sqrt(F(5),unit)+1,unit)*F(355,113)
    return int(unit*(F(2,5)-z/dens))+1

def certify(m,k,hmax,hmin,reserve=None):
    # h endpoints in thousandths, a=k/1000
    def val(t):
        q=N-t
        return 0 if q<=0 else unit*q**3*(3*t*t+9*t*N+8*N*N)//(40*N**5)
    def cost(b):
        z=isqrt(hmax*hmax*b//(16000*k))+1
        return val(z)
    loss=limit(k)*m if reserve is None else reserve
    assert 4*cost(N*N)>loss
    # At smaller heights even the first column suffices.
    if reserve is None:
        assert 4*val(isqrt(hmin*hmin*2*N*N//(16000*k))+1)>loss
    def band(l):
        cap=loss+2*(1+val(isqrt(l*l*N*N//(4000*k))))
        count=0
        boxes=[(0,N,0,4*N),(0,N,4*N,None)]
        while boxes:
            i,j,x,y=boxes.pop()
            count+=1
            r=isqrt(N*N+x*x-i*i)+1-x
            a=cost(r*r+(N-i)**2)
            b=cost(r*r+(N+j)**2)
            if 2*(a+b)>loss:continue
            if y is not None:
                s=isqrt(N*N+y*y)+1+y
                if 2*(a+b+2*cost(s*s+N*N))>cap:continue
            if y is None or (j-i>=y-x):
                v=(i+j)//2
                assert i<v<j,(l,hmax,i,j,x,y,count)
                boxes.extend(((i,v,x,y),(v,j,x,y)))
            else:
                v=(x+y)//2
                assert x<v<y,(l,hmax,i,j,x,y,count)
                boxes.extend(((i,j,x,v),(i,j,v,y)))
        return count
    z=0
    for u in range(hmax,hmin,-10):
        hmax=u
        z+=band(max(hmin,u-10))
    return z

if __name__=='__main__':
    for m,k,end,lo in [(6,775,1810,1580),(7,770,1770,1550),
                       (8,763,1736,1510),(9,763,1705,1470),(10,757,1675,1430)]:
        print(m,end,k,lo,limit(k),certify(m,k,end,lo),flush=True)
