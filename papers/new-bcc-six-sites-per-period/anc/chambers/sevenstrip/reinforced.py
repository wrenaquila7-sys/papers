"""End switches on strips. Indices 1,2,3,4,5 in ALLSTACKS, refining case 0."""
from fractions import Fraction as F
def constraints(w,t,d=5):
    h,p,H=w[:3]
    z=w[3:3+d+1]
    C=[H-sum(z)+(z[0]+z[-1])/2,2-p,h-2]
    for i in range(d-1):
        C.append(sum(z[i:i+3])-2)
    C.extend(-x for x in z)
    for i,T in enumerate(t):
        x,y,v=(z if i==0 else z[::-1])[:3]
        I=4+d+18*i
        a,b,k,o,z0,u,t0,D,f,r,l,q,j,Dm,s,bm,qm,jm=w[I:I+18]
        C.extend([a*a+b*b+h*h/4-1,(p/2-a)**2+(b-x)**2-1])
        if T==1:
            C.append(x+y+v/2-b-1)
        else:
            C.extend([x+y-b-k,k*k+(a-p*(2 if T==2 else 0)/4)**2-1])
        if T in (3,4):
            C.extend([(p/2-a)**2+(b-x)**2+u*u+D*D-1,k*k+a*a+t0*t0+f*f-1])
            if T==3:
                C.extend([r*r+l*l+h*h/4-1,(p/2-r)**2+(l+x)**2-1,y+v-1-l])
            else:
                C.append(3*p/2-u-t0-2)
        if T>=5:
            for sign in (-1,1):
                B=b+sign*z0
                C.extend([(o+sign*a)**2+B*B+h*h/4-1,
                       (sign*(p/2-a)-u)**2+(B-x)**2+(D*D if sign>0 else Dm*Dm)-1,
                       (t0-sign*a)**2+(x+y-B)**2+f*f-1])
            C.extend([r*r+l*l+h*h/4-1,(p/2-r)**2+(l+x)**2-1,
                      p/2-u-t0-r-q,h/2-D-f-j,q*q+(y-l)**2+j*j-1])
            if T==5:
                C.extend([o-u,(p-o-t0)**2+(x+y)**2-4])
            else:
                C.extend([u-o,(p/2+o-u-r)**2+(l+x)**2+D*D-1])
                C.extend([s*s+bm*bm+h*h/4-1,(p/2-o+u-s)**2+(bm+x)**2+Dm*Dm-1])
                if T==6:
                    C.extend([p/2+u+t0-s-qm,h/2-Dm-f-jm,qm*qm+(y-bm)**2+jm*jm-1])
                if T==7:
                    C.extend([y+v-1-bm])
                if T==8:
                    C.extend([(p+o+t0)**2+(x+y)**2-4])
                if T==9:
                    C.extend([(p-o-t0)**2+(x+y)**2-4])
    return C

