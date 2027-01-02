"""Subsix refinements. Keep degree two separate and exploit the cost of higher degrees."""
from high import *
def cmatrix(d,J):
    pairs=[(i,j) for i in range(2,J+1) for j in range(i,J+1)]
    G=[A(1)]
    for i in range(2*J):G.append(G[-1]*(d+2*i))
    def entry(i,j,k):
        l=(i+j+k)//2
        if (i+j+k)%2 or max(i,j,k)>l: return A(0)
        return (G[i]*G[j]*G[k]*factorial(i)*factorial(j)*factorial(k)*(1 if i==j else 2)).sqrt()/(G[l]*factorial(l-i)*factorial(l-j)*factorial(l-k))
    return pairs,[[entry(i,j,k) for k in range(2,J+1)] for i,j in pairs]
def spec(M):
    v=arb_mat([[1] for _ in range(M.ncols())])
    for i in range(9):
        w=M*v
        if i<8: v=arb_mat([[a.abs_upper()+A('1e-60')] for a in w.entries()])
    ratios=[(a/b).abs_upper() for a,b in zip(w.entries(),v.entries())]
    assert all(x.is_finite() for x in ratios)
    return max(ratios)
def triple(M,C,pairs,J):
    V=arb_mat([[M[i,j]*v for j,v in enumerate(row)] for i,row in enumerate(C)])
    S=spec(V.transpose()*V).sqrt()
    # C222, C224, op norm on two indices >=3, and pure high block
    X=arb_mat([[V[pairs.index((2,j)),k-2] for j in range(3,J+1)] for k in range(3,J+1)])
    Y=arb_mat([[V[a,k-2] for k in range(3,J+1)] for a,(i,j) in enumerate(pairs) if i>=3])
    return [V[0,0],V[0,2],spec(X)/A(2).sqrt(),spec(Y.transpose()*Y).sqrt(),S]
def square(d,B,vals):
    return sum(u*b*b for u,b in zip(B,vals))
class Fine(Sphere):
    def __init__(self,d,s,B,J=15,J4=0):
        super().__init__(d,F(1,s),0,B)
        self.n3=J
        self.n4=J4
        n=R(d)/2
        h=self.h
        self.trip,self.C=cmatrix(d,J)
        if J4:
            self.quad,self.Q,_=diagram(d,J4)
        Jmax=max(J+2,int((d//2+16)*F(7,6))-d//2+4)
        if J4: Jmax=max(Jmax,int((d//2+16)*F(6,5))-d//2+4)
        c3=[A(2)**(A(j)/2) for j in range(Jmax+1)]
        c4=[A(3)**(A(j)/2) for j in range(Jmax+1)]
        # on 0..T only, use addition-theorem bound near origin if needed
        def harmonics(i):
            r,u,v=self.pts[i]
            b=[u,v]
            if i==0: return [u]+[A(0)]*(Jmax+1)
            ctx.prec=128+Jmax*5
            for j in range(2,Jmax+2):
                b.append((d+2*j-4)*b[-1]/r-b[-2])
            ctx.prec=112
            return b
        wts=[]
        self.outer=[]
        finished=False
        b=harmonics(0)
        for i,(l,z) in enumerate(zip(self.pts,self.pts[1:])):
            r,u,v=l
            t,x,y=z
            W=(t**d-r**d)/d
            if not finished:
                a=harmonics(i+1)
                if not a[2]>0 or a[3]/a[2]*h>R('.43'): finished=True
            if finished:
                err=h*h*(u*u+v*v).sqrt()*(1+(d-1)/r)/8
                self.outer.append((W,top(abs(u),abs(x))+err))
                continue
            if i==0:
                # q>4 and norm of all angular projections <=1 pointwise, put mass separately
                self.origin=W
            else:
                # At most one phi zero per cell. log-concavity if no crossing
                H=h*h*cap((u*u+v*v).sqrt()*(1+(d-1)/r),1/A(d))/8
                if u*x>0 and h*(y/x-v/u)<R('.25'):
                    m=(h/4*(y/x-v/u)).exp()
                    p0,p1=m*abs(u),m*abs(x)
                else: p0=p1=top(abs(u),abs(x))+H
                # log b_j slopes, bound all y_j' by y_2'
                f=h/4*(a[3]/a[2]-b[3]/b[2])
                rat=(h*h/(4*r*t)).exp()
                # check last harmonic dominates all following ones for the weighted sup
                assert t<n+Jmax
                for side,bb,P0 in [(r,b,p0),(t,a,p1)]:
                    # log b_j chord estimate, capped using Sonine at each endpoint
                    bs=[A(0),A(0)]
                    geom=f.exp()*rat
                    amp=side/d
                    for j in range(2,Jmax+1):
                        geom*=rat
                        amp*=side/(d+2*j-2)
                        bs.append(cap(bb[j].abs_upper(),amp)*geom)
                    def high(C,k):
                        if not k: return A(0)
                        return max((C[j]*bs[j]).upper() for j in range(k+1,Jmax+1))
                    # for *all intermediate radii*, ratio from Jmax on via the Bessel ratio bound
                    U=t/(n+Jmax)
                    assert U/(1+(1-U*U).sqrt()) < 1/A(3 if J4 else 2).sqrt()
                    wts.append(((A(d-1)*h*h/(4*r*t)).exp()*h/2*side**(d-1),P0,bs[:J+1],high(c3,J),high(c4,J4),
                                max(v.upper() for v in bs[3:])))
            b=a
        self.wts=wts
        self.A3=arb_mat([[b[i]*b[j] for i,j in self.trip] for w,p,b,*_ in wts]).transpose()
        if J4: self.A4=arb_mat([[b[i]*b[j] for i,j in self.quad] for w,p,b,*_ in wts]).transpose()
        self.bound=lru_cache(None)(self.bound0)
    def bound0(self,x):
        q=R(x)
        den=self.integrals(x)[0]
        Xi=(self.origin+sum(w*a**q for w,a in self.outer)+self.tailI(q,self.P))/den
        w3=[w*f**(q-3)/den for w,f,*_ in self.wts]
        M22=sum(w*a*b[2]**2 for w,(_,a,b,*_) in zip(w3,self.wts))
        M2h=sum(w*a*hi**2 for w,(_,a,_,_,_,hi) in zip(w3,self.wts))
        Y=arb_mat([[w*y for y in b[2:]] for w,(_,a,b,*_) in zip(w3,self.wts)])
        A0,B,C,D,S=triple(self.A3*Y,self.C,self.trip,self.n3)
        T3=sum(w*h3**3 for w,(_,_,_,h3,*_) in zip(w3,self.wts))
        m4=A(1)
        if self.n4:
            w4=[w/a for w,(_,a,*_) in zip(w3,self.wts)]
            X=arb_mat([[w*b[i]*b[j] for i,j in self.quad] for w,(_,_,b,*_) in zip(w4,self.wts)])
            ms=perron(self.A4*X,self.Q)
            e4=sum(w*h4**4 for w,(_,_,_,_,h4,_) in zip(w4,self.wts))
            m4=(ms.sqrt()+e4.sqrt())**2
        result=[M22,M2h,A0,B,C,D,S,T3,m4,Xi]
        assert all(x.is_finite() and x>=0 for x in result)
        return [v.upper() for v in result]
    def moments(self,x):
        raise NotImplementedError("Use Sub.sub for the joint bounds")
