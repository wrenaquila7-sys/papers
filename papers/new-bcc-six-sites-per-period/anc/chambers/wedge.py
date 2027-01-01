"""A single period, angular overlap. Standard Python integers only."""
from vertical import limit, D, unit, F
from math import isqrt
from functools import lru_cache

L=1000000
C=100000000
T=65536
Q=100000
P=[0]*(Q+1)
for j in range(Q,0,-1):
    u=Q*Q-j*j
    P[j-1]=P[j]+isqrt(u**3)

@lru_cache(None)
def cos(j):
    assert 0<=j<=T
    if 2*j>T:
        l,u=cos(T-j)
        return -u,-l
    def val(x,y,k):
        num=1;den=1
        z=C
        for m in range(1,k+1):
            num*=x*x;den*=y*y*2*m*(2*m-1)
            z+=(-1)**m*num*C//den
        return z
    # Odd terminal term for lower estimate, even for upper
    return max(0,val(j*355,T*113,7)),min(C,val(j*314159,T*100000,8)+8)

def angle(l,R):
    if l+R<=L:return T
    i,j=0,T
    while j-i>1:
        k=(i+j)//2
        if cos(k)[1]*2*l*R<=C*(l*l+R*R-L*L):j=k
        else:i=k
    return j

def certify(h0,h1,R,k,density=1463504,outside=None,prices=None):
    assert h0<=h1 and h0%2==h1%2==0
    assert (h0//2)**2+R*R>L*L and 0<R<L
    A=k*L*L//1000;w=h1//2;E=limit(k,F(density,L))
    if outside is not None:E=outside
    assert A<=(h0//2)**2
    target=2*E*(isqrt(A**5)+1)*Q**4
    def cap(u,j):
        x,y=cos(j)
        b=A-u*u+u*u*x*x//(C*C)
        if b<=0 or x<=0:return 0
        m=w*w+u*u-A+b
        s=w*w-u*u+(2*u*u*y*y+C*C-1)//(C*C)
        assert s>=0
        z=1+isqrt((s*Q)**2//(4*m*b))
        if z>=Q:return 0
        return (u*x//C)*b*b*P[z]
    def accept(l,u):
        # A whole-azimuth average suffices for a short distance.
        z=1+isqrt((u*u+w*w)*L*L//(4*A))
        t=angle(l,R)
        def ok(x,y):
            if prices is None:return x>2*y
            a,b,c=prices
            return t*x>2*(a*t-b*T)*y and t*x>(a*t-c*T)*y
        if ok(4*D(F(z,L))*unit,E):return True
        for n in [16,64,256,1024,4096]:
            v=sum(cap(u,(j*t+n-1)//n) for j in range(1,n+1))
            if ok(v*4*unit*(u*u if l*l>=A else l*l),n*(target//2)*u*u):return True
            if (u-l)*n>100000:break
        return False
    work=[(0,L+R)]
    count=0
    while work:
        l,u=work.pop();count+=1
        if accept(l,u):continue
        if u-l<=1:
            raise AssertionError((h0,h1,l,u))
        m=(l+u)//2
        work.extend([(l,m),(m,u)])
    print(h0,h1,R,k,density,E,count,flush=True)

if __name__=='__main__':
    a=1905100
    for b,r,k in [
        (1905150,304383,907),
        (1905200,304305,907),
        (1905400,304226,907),
        (1906000,303913,907),
        (1907000,302980,908),
        (1910000,301400,908),
        (1918000,296610,908),
        (1935000,283410,896),
        (1970000,252900,870),
        (2030000,172560,824),
        (2080800,156000,820),
    ]:
        certify(a,b,r,k);a=b

