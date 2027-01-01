"""Angle-weighted overlap for the vertical switch graph, integer replay."""
from wedge import L,C,T,Q,P,cos,limit,D,unit,F,isqrt

def certify(h0,h1,rate,which):
    assert h0<=h1 and h0%2==h1%2==0 and 1000<rate<1500
    w0=h0//2;w=h1//2
    R=(1+isqrt(L*L-w0*w0)) if which!='missing' else 220000
    A=w0*w0
    k=F(A*1000,L*L)
    E=limit(k)
    # index of an upper bound for the angle using r cos(theta) >= (r^2-w^2)/(2R)
    def angle(l):
        if l*l+2*l*R<=w*w:return T
        i,j=0,T
        while j-i>1:
            q=(i+j)//2
            if cos(q)[1]*2*l*R<=C*(l*l-w*w):j=q
            else:i=q
        return j
    goal=E*(isqrt(A**5)+1)*Q**4
    assert which in ('high','missing','low')
    d=(2*w+2)//3 if which=='high' else w
    copies=1 if which=='high' else 2
    def cap(u,j):
        x,y=cos(j)
        b=A-u*u+u*u*x*x//(C*C)
        if b<=0 or x<=0:return 0
        m=d*d+u*u-A+b
        s=max(0,d*d-u*u+(2*u*u*y*y+C*C-1)//(C*C))
        z=1+isqrt((s*Q)**2//(4*m*b))
        if z>=Q:return 0
        return (u*x//C)*b*b*P[z]
    def accept(l,u):
        t=angle(l)
        # bound for the scaled average E_sector by a strict comparison
        def ok(x,y):
            if which!='low':return 1000*x>2*rate*y
            return 3000*x>4*rate*y and 2000*t*x>(4*rate*t-(rate-1000)*T)*y
        z=1+isqrt((u*u+d*d)*L*L//(4*A))
        U=2*copies*D(F(z,L))*unit
        if ok(U,E):return True
        v=0
        for n in [16,64,256,1024,4096,16384]:
            v=sum(cap(u,(j*t+n-1)//n) for j in range(1,n+1))
            if ok(2*copies*v*unit*(u*u if l*l>=A else l*l),n*goal*u*u):return True
            if (u-l)*n>60000:break
        return False
    work=[(0,R+1+isqrt(R*R+w*w))]
    count=0
    while work:
        l,u=work.pop();count+=1
        if accept(l,u):continue
        if u-l<=1:
            raise AssertionError((h0,h1,which,l,u))
        m=(l+u)//2
        work.extend([(l,m),(m,u)])
    print(h0,h1,rate,which,R,E,count,flush=True)

def main():
    a=1887900
    for b in [1888000,1888180,1888420,1888750,1889150,1889700,1890400,1891400,1892700,1894500,1896800,1899900,1903900,1905200]:
        for ty in ['low','high','missing']:
            certify(a,b,1306,ty)
        a=b
if __name__=='__main__':
    main()
