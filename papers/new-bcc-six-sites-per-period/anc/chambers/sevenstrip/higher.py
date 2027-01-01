from sixmore import constraints as prior
def constraints(w,t,d):
    C=prior(w,t[:2],d)
    h,p,H=w[:3]
    z=w[3:4+d]
    T=t[2]
    assert t[0]==6
    x,y,v,g=z[:4]
    if T==1:C.append(x+y+v+g-2)
    if T==2:C.extend([x+y+v-1-w[-1],w[-1]**2+h*h/4-1])
    if T>=3:
        i=d+4
        a,b,k,o,z0,u,t0,D,f,r,l,q,j,Dm,s,bm,qm,jm=w[i:i+18]
        r,s,t,l,L,M=w[-6:]
        X=p/2+(o-u)*(1 if T==3 else -1)
        de=D if T==3 else Dm
        C.extend([x+y+v-1-t,y+v-1-l,X-r-s,h/2-de-L-M,r*r+t*t+L*L-1,s*s+l*l+M*M-1])
    return C
