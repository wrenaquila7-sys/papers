"""Exact supports from wedge.cpp, rational inequalities and Arb constants for FAN."""
from fractions import Fraction as Q
from flint import arb as F,ctx
from math import isqrt,sqrt
import subprocess,sys
from pathlib import Path
ctx.prec=160
R=Path(__file__).resolve().parent
def f(q):return F(q.numerator)/q.denominator
pi=F.pi()
x=8/F(27).sqrt()
t=(F(1)/3).acos()
b=4*pi/3
db=5*F(5).sqrt()*pi/24
rho=(12*t-4*pi)/x
def D(z):return (1-z)**3*(3*z*z+9*z+8)/40
def W(a):
    y=f(a);u=(2/(3*y)).sqrt()
    assert u<1 and y<F(8)/9
    return y**2*y.sqrt()*(F(2)*rho/5-24*t*D(u)/x)
def plane(L,a,B,twice=False,M=96):
    # Reference values only select a partition of the integral. All selections are safe.
    A=L*L
    S=(sqrt(1-float(A)/4)+sqrt(1-float(B)/4))**2
    line=' '.join(str(round(float(q)*10**6)) for q in [A,B,S,a])
    raw=subprocess.check_output([str(R/'wedge')],text=True,input=f'{M} {line}\n')
    p,q,h,u,n=map(int,raw.split())
    assert n==80*M**5 and 0<=u<n
    if twice:p=q=Q(p+q,2)
    return (Q(p,n),Q(q,n),Q(h,n),Q(u,n)),line
def major(L,a,p,k):
    A=L*L;beta=p[1]-p[2]/4;alpha=p[0]-p[2]/4;gamma=p[2]
    assert min(beta,alpha,gamma)>0
    ans=[]
    for j in [0,4,6,7,8,9,10]:
        u=gamma*j/10
        # Coefficients left on A and B after a weighted AM-GM bound on P.
        if j==0:ax,by,add=alpha,beta,0
        else:
            v=Q(1) if k==2 else u/(4*beta)
            ax=alpha-u*v/4;by=beta-u/(4*v);add=u*(2+v+1/v)
        y=add+p[3]*a+max(ax*A,0)+max(by*(A if k==2 else 4),0)
        ans.append((y,gamma-u))
    return ans
def root_lo(q):
    assert q>=0
    return Q(isqrt(10**16*q.numerator//q.denominator),10**8)
def sig(P,L):
    h=Q(9,5)
    l=L*L/(4*Q(4,5))
    s=max(2*l,(P-L*L/2)/Q(4,5),root_lo(max(0,8*(P-2))))
    return max(l*l,l*(s-l),h*(s-h))
def check(L,a,B=Q('1.95'),M=96,detail=False):
    d0=Q('1.2')
    assert d0<L and L*L<4*a
    X=W(a)
    Wplus=Q(int(float(X)*10**11)+3,10**11)
    assert f(Wplus)>X
    cap=b*f(a)**2*f(a).sqrt()
    denom=2*cap*(F(2)/5-D(f(L)/(2*f(a).sqrt())))
    charge=denom-2*b*X/db
    def ratio(n,l):return b*X/(cap*(F(2)/5-n*D(f(l)/(2*f(a).sqrt()))))
    near=ratio(1,d0);large=ratio(F(4)/3,L)
    if detail:print('L',L,'a',a,'W',X.str(14),'required',charge.str(15),'cheap',near.str(14),'large',large.str(14))
    credit=F(1)
    for k in (1,2):
        p,line=plane(L,a,B if k==1 else L*L,k==2,M)
        # Sample lower P endpoint for sigma, upper for support. All slopes nonnegative.
        forms=major(L,a,p,k)
        den=2000
        def term(j):
            P=Q(j,den)
            V=min(A+(P+Q(1,den))*E for A,E in forms)
            return ((a-Wplus-V)*sig(P,L),j)
        val,j=min(term(j) for j in range(int(den*L*L),4*den))
        price=f(val*d0)*pi/(3*k)
        credit=credit.min(price)
        if detail:print('terms',k,'assignment',M,line,'plane',*p,'min at',j,'/',den,'product',val,'payment',price.str(15))
    high=2*b*X/(denom-credit)
    if detail:print('isolated',high.str(16),'strict density',high.min(near).min(large).str(16))
    return high.min(near).min(large),credit
if __name__=='__main__':
    if len(sys.argv)>1:
        for arg in sys.argv[1:]:
            L,a,B=map(Q,arg.split(','))
            res,credit=check(L,a,B,detail=True)
            print('passes',res>db)
    else:
        res,credit=check(Q('1.28'),Q('.76'),detail=True)
        assert res>db and credit>0
