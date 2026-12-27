"""Independent arithmetic checks for the angular arguments, including controls."""
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path
from itertools import product
import sympy as sp
import mpmath as mp
assert __debug__
HERE=Path(__file__).resolve().parent
def f(x):return F(str(x))
def rt(x):
    u=10**15
    return F(isqrt(x.numerator*u*u//x.denominator)+1,u)
def le(title,x,y):
    print(title,float(x),'<',y)
    assert x<f(y)
def ep(x):
    if x<0:return 1/sum((-x)**j/factorial(j) for j in range(30))
    return sum(x**j/factorial(j) for j in range(30))+2*x**30/factorial(30)
def symbolic():
    R,t,x,y,S,T,Y,Z,U,M,m,theta,d=sp.symbols('R t x y S T Y Z U M m theta d')
    assert sp.simplify(d*x*x+x*y+ (y-2*(1-2*d*theta)*x/(2*theta))**2*theta/(4*(1-d*theta)) - (x+theta*y)**2/(4*theta*(1-d*theta)))==0
    z=(1+t*(2*x*y+y*y))**(-sp.Rational(1,2))
    X=R*(x+y)*z
    assert sp.simplify(sp.diff(X,y)-R*(1-t*x*x)*z**3)==0
    assert sp.simplify((1-X*X*t/R**2)-(1-t*x*x)*z*z)==0
    # beta integral multipliers via ratio of successive arguments
    l,i,j=sp.symbols("l i j")
    # a_{i,j,l}=(-1)^l(2sqrt(t))^l Gamma((j+l+1)/2) Gamma((n+i-j+l-1)/2)
    # divided by 2 t^((j+1)/2) l! Gamma((n+i)/2)
    rat=4*t*(j+l+1)/2*(1/t+i-j+l-1)/2/((l+1)*(l+2))
    assert sp.simplify(rat-(1+(i-j+l-1)*t)*(j+l+1)/((l+1)*(l+2)))==0
    # divided difference recurrence in the t variable
    a=1+(i-2)*t
    mn=((a-t)*U-t*x)/(a*(1-t*x*x))
    assert sp.simplify((mn-U)/t-((a*x*x-1)*U-x)/(a*(1-t*x*x)))==0
    assert sp.simplify(((1/a-x*mn)-(1/(1-t)-x*M))/t+(i-1)/(a*(1-t))+x*(mn-M)/t)==0
    # (11) with b=sqrt(1+h)>0
    b=sp.symbols("b",positive=True)
    assert sp.factor(1/b-1+(b*b-1)/2-(b-1)**2*(b+2)/(2*b))==0
    assert sp.factor((b+1)**2-(b+2)/2)==b*(2*b+3)/2
    # Stirling factors
    for k in (9,13):
        B=[sp.bernoulli(2*j)/(2*j*(2*j-1)) for j in range(1,k+1)]
        vals=['1/12','-1/360','1/1260','-1/1680','1/1188','-691/360360','1/156','-3617/122400','43867/244188','-174611/125400','854513/63756','-236364091/1506960','8553103/3900']
        assert all(B[j]==sp.Rational(vals[j]) for j in range(k))
        assert sum(abs(B[j-1])*(4**j-1)*sp.Rational(3,80)**(2*j-1) for j in range(1,k+1))<sp.Rational(1,20)
    print('PASS angular Jacobian, recurrences, shift, square and Stirling coefficients')
def calibration(w):
    one=F(1)
    n=30
    if w:
        Rmin,Rmax,ml,mh,be,Q,ell,bb=map(f,[1.41,2,.83,.96,.61,.75,.45,.49])
        A,delta,ps=map(f,[3.104,.099,.105])
        cp,st,db=map(f,[.36,.893,1])
        dh,dc,bb1=map(f,[2e-7,8.2e-8,1.56])
        N,Np,Npp,Y,Yp,B,Bp=map(f,[3e-10,4e-9,8e-8,2e-9,3.5e-8,2e-9,3.5e-8])
        gmax=map(f,[7e-10,1.1e-8,2.5e-7,5e-9,1e-7,5e-9,1e-7])
        assert delta/(1-rt(delta/Q))<f(.156)
        assert delta/(1-f(.156)/(4*Q))<ps
        assert f(.52)-4*ell*delta/(n*be)-f(.005)>f(.50)
        r=f(25)*5
        eta,theta,row=map(f,[.001,.22,.13])
    else:
        Rmin,Rmax,ml,mh,be,Q,ell,bb=map(f,[1,1.415,.79,.9,.65,.25,.62,.65])
        A,delta,ps=map(f,[1.04,.03,.05])
        cp,st,db=map(f,[.25,1.183,1.3])
        dh,dc,bb1=map(f,[4e-7,1e-6,.74])
        N,Np,Npp,Y,Yp,B,Bp=map(f,[3e-11,8e-10,7e-8,2e-10,4e-8,6e-11,1.5e-8])
        gmax=map(f,[5e-11,2e-9,1.2e-7,1e-9,1e-7,1e-9,4e-8])
        assert delta/(1-rt(delta/Q))<ps
        assert f(.56)-f(1.1)*cp*rt(F(1,n))-f(.005)>f(.50)
        r=f(12)*12
        eta,theta,row=map(f,[.001,.33,.14])
    assert A>(Rmax**2-1)*n/(n-1)
    assert 2*F(29,30)**2*ml**2>1
    h=f(1.1)/bb
    aa=bb1*h
    gma=list(gmax)
    vals=[N/bb,(Np+aa*N)/bb,(Npp+2*aa*Np+bb1**2*(2*h*h+2/bb)*N)/bb,
        (Y+h*N)/(Rmin*bb),(Yp+h*Np+(h*h+2/bb)*bb1*N+aa*(Y+h*N))/(Rmin*bb),B/bb,(Bp+aa*B)/bb]
    for a,b in zip(vals,gma):le('quotient',a,b)
    assert f(2.01e-6)*f(.07 if w else .08)+gma[1] <dh*f(.8 if w else .7)
    assert gma[3]+dh*f(.38 if w else 1.5)<=dc
    assert gma[2]+dh*f(3.5 if w else 1.6)<f(.999e-6)
    assert gma[4]+dh*f(1.14 if w else 3)<f(2e-6)
    assert gma[6]+dc*A*f(.6)<f(2e-6)
    assert gma[5]+dc*Rmax*f(.83)<f(4e-6)
    le('b norm',rt(delta*mh*ell/be)+ps/(be*Rmin**2),cp)
    assert 1/Rmin+rt(F(1,n))<st
    xn=rt(F(1,n))
    le('T variance',rt(F(n,n-2))+st*rt(F(2)),3)
    le('T mean',st+db*xn+3*A*f(.6 if w else 2),7 if w else 8)
    for x,y,bound in [(1,rt(F(2)),3.3),(rt(rt(F(5))),rt(rt(F(24))),6)]:
        le('T norm',x*rt(F(n,n-2))+cp+db*xn+st*y*(mh+cp*xn),bound)
    L=r*(1+8*ps)
    g=rt(row*(1+8*ps))+(f(.0002)+theta*3*eta)*rt(L)
    le('row',g,.503 if w else .461)
    le('row loss',g*g/(4*theta*(1-theta)*f(.499)),.74 if w else .49)
    assert g*g/(4*theta*(1-theta)*f(.499))+L*f(.001)<1
    assert g*g/(4*theta*(1-theta)*f(.499))+L*f(.01)>1 # control
    x,L,c,H,C,p,j,qq=map(f,([2.625,.195,4.95,2.5,1.05001,1.51,1.49,21] if w else [2,.64,4,.85,.951,1.7,1.5,14]))
    assert L*F(14,15)>c*ep(-f(.48)*x*x)
    assert c*x-f(1.00001)-H-f(.001)*f(.83)*Rmax-C*Rmax*x>p*x
    assert 1+8*(c*x-f(1.01)-f(.75 if w else .85)*Rmax*(x+f(.83)))>qq*x
    assert C*Rmax*(f(.83)+theta*x)+f(.935 if w else .855)<j*x
    assert j*j<row*p*qq
    print('PASS constants for', 'wider' if w else 'calib')
def transfer():
    sig=F(29,30)
    d=f(.89)
    r=rt(F(1,30))
    h=rt(1/(2*f(.96)))
    assert h*f(.15)*rt(F(24))<f(.54)
    assert f(.54)*rt(F(17))<3
    assert 2/(sig*(f(.79)-f(.25)*r))<3
    assert 2/rt(f(.7)*f(.96))<f(2.5)
    assert 2*rt(rt(F(120,7)))/rt(f(.96))<5
    le('j transfer',f(2e-6)*(h*rt(2*(f(3.3)**2+f(3.675)**2))+f(2.5)),.0002)
    le('g transfer',f(2e-6)*(h*2*f(6.75)*f(1.87)*2+5)/sig,.0002)
    le('F+g quadratic loss',(f(3.675)**2*3+f(4.5)*f(2.5)**2+3*f(6.75)*5*2/rt(f(.96))+200)*f(1e-6),.001)
    le('F+g U loss',f(1e-6)*(2*f(3.3)*2*r/rt(d)/sig+f(1.5)*f(3.3)*r/d+54*rt(F(16,15))/(2*d)),.0002)
    le('away', f(1.5e-6)*f(3.3)**2/f(.15)**2+f(2e-6)*f(3.3)/f(.15),.001)
    assert ep(-F(29,15))/(F(29,30)*2*f(1.24)*f(.75))<f(.09)
def numerical():
    mp.mp.dps=60
    worst=mp.mpf(0);bad=mp.mpf(0)
    for n,x,m,j in [(30,-2,1,1),(31,.73,11,7),(53,1.55,18,0),(71,-1.21,0,0),(30,2.625,17,12)]:
        t=mp.mpf(1)/n
        x=mp.mpf(x)
        def v(i,j):
            return mp.beta((j+1)*mp.mpf('.5'),(n+i-j-1)*mp.mpf('.5'))/2*t**(-(j+1)*mp.mpf('.5'))
        a=[v(m,j),-(1+m*t)*v(m+2,j+1)]
        for l in range(450):
            a.append(a[l]*(1+(m-j+l-1)*t)*(j+l+1)/((l+1)*(l+2)))
        S=mp.polyval(list(reversed(a)),x)
        E=mp.quad(lambda y:y**j*(1+t*(2*x*y+y*y))**(-mp.mpf(n+m)/2),[0,1,4,mp.inf])
        worst=max(worst,abs(S/E-1))
        bad=max(bad,abs((S-2*a[1]*x)/E-1))
    print('FLOAT relative integral error',mp.nstr(worst,6),'sign error',mp.nstr(bad,6))
    assert worst<mp.mpf('1e-36') and bad>.05
if __name__=='__main__':
    symbolic();calibration(False);calibration(True);transfer();numerical()
    print('PASS')

