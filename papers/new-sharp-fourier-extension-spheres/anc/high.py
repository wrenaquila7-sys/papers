from run import *
class Two(Sphere):
    def __init__(self,d,s,B):
        super().__init__(d,F(1,s),0,B)
        h=self.h
        self.m2=[]
        self.X=[]
        done=False
        for l,z in zip(self.pts,self.pts[1:]):
            r,u,v=l
            t,x,y=z
            D=(t**d-r**d)/d
            if not done:
                w=d*y/t-x
                f=(d+2)*w/t-y
                if not (w>0 and f>0 and f<w and x>0 and h*(y/x-v/u)<R('.4')): done=True
            if done:
                assert r>0
                err=h*h*cap((u*u+v*v).sqrt()*(1+(d-1)/r),1/A(d))/8
                self.X.append((D,top(abs(u),abs(x))+err))
            elif r.is_zero():
                self.m2.append((D*t**4/(d*(d+2))**2,A(1)))
            else:
                b=d*v/r-u
                e=(d+2)*b/r-v
                # log b2 chord and log phi chord, r^(d-1) trapezoid using log concavity
                m=(h/2*(2/r-2/t+f/w-e/b)+A(d-1)*h*h/(4*r*t)).exp()  # + chord error of (d-1) ln rho
                j=(h/4*(y/x-v/u)).exp()
                self.m2.extend([(m*h/2*r**(d-1)*b*b,j*u),(m*h/2*t**(d-1)*w*w,j*x)])
    def moments(self,x):
        q=R(x)
        den=self.integrals(x)[0]
        Xi=(sum(w*a**q for w,a in self.X)+self.tailI(q,self.P))/den
        return {2:sum(w*a**(q-2) for w,a in self.m2)/den},Xi
def big(d,s,B):
    return Checker(Two(d,s,B))
