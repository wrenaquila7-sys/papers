"""Radial quadrature, harmonic moments and real powers. Endpoints are rational. Bounds use Arb."""
from flint import arb as A, arb_mat, ctx
from math import comb, factorial
from fractions import Fraction as F
from functools import lru_cache
import sys
ctx.prec=112
def R(x):
    return A(x.numerator)/x.denominator if isinstance(x,F) else A(x)
def cap(x,y):
    return x.min(R(y)).upper()
def top(x,y):
    return x.max(R(y)).upper()
def pr(x):
    return R(x).str(9,radius=False)
def val(d,r):
    n=A(d)/2
    return (-r*r/4).hypgeom_0f1(n), r/d*(-r*r/4).hypgeom_0f1(n+1)
def L(x):
    return (x-2)*x.log()-(x-1)*(x-1).log()
def tail(d,B):
    nu=A(d-2)/2
    assert B>nu
    # Watson, envelope P*(B/r)^(nu+1/2)
    return (nu+1).gamma()*(2/B)**nu*(2/A.pi()/(B*B-nu*nu).sqrt()).sqrt()
def dim(d,j):
    return comb(d+j-1,j)-comb(d+j-3,j-2)

# Gaussian diagram constants via h_i h_j expansion
def diagram(d,J):
    deg=list(range(2,J+1))
    pairs=[(i,j) for i in deg for j in deg if i<=j]
    G=[A(1)]
    for i in range(2*J): G.append(G[-1]*(d+2*i))
    D={}
    def herm(i,j,r):
        return comb(i,r)*comb(j,r)*factorial(r)*(A(factorial(i+j-2*r))/(factorial(i)*factorial(j))).sqrt()
    for i,j in pairs:
        D[i,j]={i+j-2*r:herm(i,j,r) for r in range(i+1)}
    def scalar(a,b):
        return sum((x*b.get(i,0) for i,x in a.items()),A(0))
    def coeff(ij,kl):
        i,j=ij
        k,l=kl
        if (i+j+k+l)%2: return A(0)
        return scalar(D[ij],D[kl])*(G[i]*G[j]*G[k]*G[l]*(1 if i==j else 2)*(1 if k==l else 2)).sqrt()/G[(i+j+k+l)//2]
    def tri(ij,k):
        i,j=ij
        if (i+j+k)%2: return A(0)
        return D[ij].get(k,0)*(G[i]*G[j]*G[k]*(1 if i==j else 2)).sqrt()/G[(i+j+k)//2]
    return (pairs, [[coeff(a,b) for b in pairs] for a in pairs],
            [[tri(a,b) for b in deg] for a in pairs])
def perron(M,C,cubic=False):
    A0=arb_mat([[M[i,j]*v for j,v in enumerate(row)] for i,row in enumerate(C)])
    if cubic: A0=A0.transpose()*A0
    v=arb_mat([[A(1)] for i in range(A0.nrows())])
    for j in range(9):
        w=A0*v
        if j<8:
            v=arb_mat([[x.abs_upper()+R("1e-90")] for x in w.entries()])
    ratios=[(x/y).abs_upper() for x,y in zip(w.entries(),v.entries())]
    assert all(t.is_finite() for t in ratios)
    rho=max(ratios)
    return rho.sqrt() if cubic else rho
class Sphere:
    def __init__(self,d,step=F(1,20),J=10,B=50,T=None):
        self.d=d
        self.J=J
        self.B=R(B)
        self.h=h=R(step)
        N=B/step
        assert N.denominator==1 and h<1
        self.P=P=tail(d,self.B)
        pts=[]
        ctx.prec=144+2*d+2*B
        for j in range(int(N)+1):
            r=R(j*step)
            u,v=val(d,r)
            assert u.is_finite() and v.is_finite() and u.rad()+v.rad()<R('1e-18')*(u.abs_lower()+v.abs_lower()),(j,r,u,v)
            pts.append((r,u,v))
        ctx.prec=112
        # first zero: at most one between nodes, by Sturm
        z=next(i for i,(_,u,v) in enumerate(pts) if u<0)
        assert all(u>0 for r,u,v in pts[:z])
        if T is None: T=F((z-1))*step
        self.cut=cut=int(T/step)
        assert cut>=2 and cut<len(pts)
        # tail interval linear interpolation, weighted endpoint masses
        cells=[]
        future=P
        core=False
        for j in reversed(range(int(N))):
            r,u,v=pts[j]
            s,x,y=pts[j+1]
            H=cap((u*u+v*v).sqrt()*(1+(d-1)/r),1/A(d)) if j else 1/A(d)
            err=h*h*H/8
            dec=(j+1<z or v>H*h or y>H*h)
            Amax=top(u,x)+err
            K=future if dec else top(future,Amax)
            future=top(future,u if dec else Amax)
            W=(s**d-r**d)/d
            right=((s**(d+1)-r**(d+1))/(d+1)-W*r)/h
            assert W>right>0
            if not core:
                # piecewise affine interpolation (absolute and positive parts convex)
                for weight,f in ((W-right,u),(right,x)):
                    cells.append((weight,top(0-f+err,0),f,err,K,dec))
            if j+1<z and u>=K: core=True
        self.kern=cells
        # I -> upper: chord |phi|+err, lower log interpolation under dr
        # T_c -> c^t times same core upper up to first decreasing point with value >= K
        self.coreN=Ncore=int(N)-len(cells)//2
        assert 1<=Ncore<z
        self.coreU=[]
        self.outU=[]
        self.L=[]
        self.inner=[]
        self.outer=[]
        self.pts=pts
        if J:
            self.pairs,self.Q,self.U=diagram(d,J)
        # moment upper b_j at endpoints + absolute interpolation error by addition theorem
        # (interpolate product using geometric interpolation where phi>0)
        def bvals(i):
            r,u,v=pts[i]
            if not i: return [A(1)]+[A(0)]*(J+1)
            return [u,v]+[(r/2)**j/(A(d)/2).rising(j)*(-r*r/4).hypgeom_0f1(A(d)/2+j) for j in range(2,J+2)]
        if J: bL=bvals(0)
        for j in range(int(N)):
            r,u,v=pts[j]
            s,x,y=pts[j+1]
            H=cap((u*u+v*v).sqrt()*(1+(d-1)/r),1/A(d)) if j else 1/A(d)
            err=h*h*H/8
            W=(s**d-r**d)/d
            right=((s**(d+1)-r**(d+1))/(d+1)-W*r)/h
            U=self.coreU if j<Ncore else self.outU
            if j and j+1<z:
                self.L.append((h*(r*s).sqrt()**(d-1),(u*x).sqrt()))
            if j and j+1<z and h*(y/x-v/u)<R('.2'):
                # log interpolation error <= h/4 * slope difference
                corr=(h/4*(y/x-v/u)).exp()
                vol=(A(d-1)*h*h/(4*r*s)).exp()  # chord error of (d-1) ln rho
                row=[(vol*h/2*r**(d-1),u*corr),(vol*h/2*s**(d-1),x*corr)]
            else: row=[(W-right,abs(u)+err),(right,abs(x)+err)]
            U.extend(row)
            if j>=cut:
                self.outer.extend(row)
            elif J:
                bR=bvals(j+1)
                # for b_j use chord + h^2/8 bound, derivative contraction or log rule
                # simple uniform upper first
                bs=[None,None]
                for k in range(2,J+1):
                    Hk=(3/A(d*(d+2)*dim(d,k))).sqrt()
                    bs.append(top(abs(bL[k]),abs(bR[k]))+h*h*Hk/8)
                # tail via |J_{nu+j}|<= (r/2)^(nu+j)/Gamma and geometric series in dimension
                def ratio(k):
                    return (s/(d+2*k))**2*dim(d,k+1)/dim(d,k)
                a=J+1
                # ratio = s²/((d+2k-2)(d+2k))*(d+k-2)/(k+1)
                assert ratio(a)<1
                fac=(s/2)**a/(A(d)/2).rising(a)
                linf=fac*(dim(d,a)/(1-ratio(a))).sqrt()
                # L2<=fac, Linfty<=linf
                self.inner.append((W,top(abs(u),abs(x))+err,bs,fac,linf))
                bL=bR
        if J:
            self.mat=arb_mat([[bs[i]*bs[j] for i,j in self.pairs] for W,f,bs,*_ in self.inner])
            self.trans=self.mat.transpose()
        self.cache={}
    def tailI(self,q,m):
        assert q*(self.d-1)>2*self.d
        return self.B**self.d*m**q/((self.d-1)*q/2-self.d)
    def integrals(self,x):
        if x in self.cache: return self.cache[x]
        q=R(x)
        low=sum(w*a**q for w,a in self.L).lower()
        core=sum(w*a**q for w,a in self.coreU)
        up=(core+sum(w*a**q for w,a in self.outU)+self.tailI(q,self.P)).upper()
        assert up>=low>0
        self.cache[x]=(low,up,core)
        return self.cache[x]
    def E(self,x,c):
        q=R(x)
        t=q/2
        den=self.integrals(x)[0]
        if c=='-':
            S=sum(W*m**t for W,m,*_ in self.kern)+self.tailI(t,self.P)
        else:
            c=R(c)
            S=self.integrals(x/2)[2]*c**t+self.tailI(t,(2-c)*self.P)
            for W,m,f,err,K,dec in self.kern:
                S+=W*top(c*(f+err),K-(1-c)*(f-err))**t
        return (((L(q)-L(t))*self.d/q).exp()*(S/den)**(1/t)).upper()
    def moments(self,x):
        q=R(x)
        assert self.J
        den=self.integrals(x)[0]
        Xi=(sum(w*a**q for w,a in self.outer)+self.tailI(q,self.P))/den
        out={}
        for k in (2,3,4):
            U=[W*f**(q-k)/den for W,f,*_ in self.inner]
            if k==2:
                M=max(sum(w*bs[j]**2 for w,(_,_,bs,*_) in zip(U,self.inner)).upper() for j in range(2,self.J+1))
            else:
                X=arb_mat([[w*bs[j] for j in range(2,self.J+1)] if k==3 else [w*bs[i]*bs[j] for i,j in self.pairs] for w,(_,_,bs,*_) in zip(U,self.inner)])
                M=perron(self.trans*X,self.U if k==3 else self.Q,k==3)
            # if cubic signed, use cross corrections by L4,L2 later
            T=sum(w*fac**2*linf**(k-2) for w,(_,_,bs,fac,linf) in zip(U,self.inner))
            if k==2:
                out[k]=top(M,T)
            elif k==3:
                out[k]=M
                T3=T
            else:
                out[k]=(M.root(2)+T.root(2))**2
                # low projection L^3 absolute by m2,m4, Hölder
                B=(M*out[2]).sqrt().root(3)
                out[3]=out[3]+3*B**2*T3.root(3)+3*B*T3.root(3)**2+T3
        return out,Xi
def rem(a,h,k,m,b):
    z=b*m**(-1/(a-k))
    return m**(a/(a-k))*((1+z)**h-sum(h.bin(j)*z**j for j in range(k)))
def score(a,h,M,b):
    a,h,b=map(R,(a,h,b))
    if 4 not in M:
        v=rem(a,h,2,M[2],b)
    else:
        v=sum(h.bin(k)*m*b**k for k,m in M.items() if k<4)
        if a>=5: v+=rem(a,h,4,M[4],b)
        else:
            assert h<=5
            v+=h.bin(4)*M[4]*b**4+b**a
    return v,1-(1+v)**(2/a)/(1+b*b)
