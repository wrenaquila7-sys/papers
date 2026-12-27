from fractions import Fraction as F
from math import factorial, isqrt
assert __debug__
def f(x):return F(str(x))
def up(x):
    D=10**11
    return F(isqrt(x.numerator*D*D//x.denominator)+1,D)
def expu(x):
    if x<0:return 1/expl(-x)
    assert x<40
    return sum(x**i/factorial(i) for i in range(80))+2*x**80/factorial(80)
def expl(x):return sum(x**i/factorial(i) for i in range(80))
def less(name,x,y):
    print(name,float(x),'<',float(f(y)))
    assert x<f(y),name
def check(k=4000,n=20000):
    t=F(1,n);eps=F(1,k);d=f(.8)
    def rel(j,s,al=f(.95)):
        low=1-s*t*(j+1)-(1+s*t)*(j+1)*(j+2)*eps/(2*al**2)
        high=F(1)
        for i in range(1,j+2): high/=1+min(s-2*i,0)*t
        return low,high
    al=f(.95);ah=f(1.05)
    q,Q=rel(0,0);l,L=rel(1,1);a,A=rel(1,2);b,B=rel(2,3)
    less('h error',k*ah*max(1/(q*(1-t))-1,1-1/Q),1.5)
    less('ell error',k*max(L/q-1,1-l/Q)/al,4.5)
    less('h dot',max(A/q**2/(1-t)-1,1-a/Q**2),.002)
    less('alpha squared ell dot',max(L*A/q**2-2*b/Q+1,2*(1+t)*B/q-l*a/Q**2-1),.006)
    c,C=rel(2,4);w,W=rel(3,5)
    less('K h second',2*max((1+2*t)*C/q**2-a*a/Q**3,A*A/q**3-c/Q**2)/((1-t)*al),.02)
    ellhi=6*(1+t)*(1+3*t)*W/q-2*l*c/Q**2-4*b*a/Q**2+2*L*A**2/q**3
    elllo=6*w/Q-2*L*(1+2*t)*C/q**2-4*(1+t)*B*A/q**2+2*l*a*a/Q**3
    assert elllo>0
    less('K squared ell second',ellhi/al**3,3)
    hi=1+16*eps;lo=1-16*eps
    assert (hi+f(1.5)*eps)*4/(5-hi*hi)<f(1.007)
    assert (lo-f(1.5)*eps)*4/(5-lo*lo)>f(.993)
    assert f(.998)+f(.994)/hi**2>f(1.98)
    assert f(1.002)+f(1.006)/lo**2<f(2.02)
    assert f(.993)/f(2.02)>f(.49) and f(1.007)/f(1.98)<f(.51)
    less('ell prime root',f(1.006)/(1-4*eps)**2/f(.998)-1,.015)
    less('ell prime root other',1-f(.994)/(1+4*eps)**2/f(1.002),.015)
    less('convex f',1-(f(.993)**2-11*eps)/f(1.002)**2,.03)
    less('p second',expu(f(.5035))*(f(1.007)**2+10*eps)+2*eps,1.7)
    assert (f(1.007)**2+12*eps)/2<f(.51)
    assert expu(f(.5035))<f(1.66)
    assert f(.97)*8/(2+8*f(1.01))>f(.76)
    assert f(.60)*(f(.993)**2-10*eps)/f(1.007)**2-10*eps>f(.57)
    assert f(.456)*f(.96)/f(1.002)-f(.85)*f(.04)/f(.998)>f(.39)
    assert max((f(.02)+F(1,63))/(1-5*eps),F(1,63)/(f(.5)-5*eps),f(2.01)*eps/(f(.05)-5*eps))<f(.038)
    # tails
    less('V second',24-4*(2-6*eps)*6*(1-7*eps)+32-(2-6*eps)**2,4.15)
    assert f(2.95)**4>F(26**4,n-1)+3*f(4.15)**2
    assert f(1.33)**4>F(4**4,n-1)+3
    z=f(.00635)
    def int4(a,x):
        return 2*sum(F(factorial(4),factorial(j))*x**j/a**(5-j) for j in range(5))/expl(a*x)
    assert f(.7)**2<z**2*f(.78)**2*n
    terms=[expu(z*144)*f(4.15)]+[int4(f(.99)-v,x) for x,v in [(12,22*z),(22,43*z),(43,70*z),(70,100*z),(100,f(.70))]]
    less('V exponential moment',sum(terms),20)
    assert int4(f(.99),110)<f(.001)
    assert expl(10)>n and expl(4)>25
    assert f(.99)*f(.78)*141>85
    assert (n-1)*f(.70)/(f(.78)*142)*(f(.774)-10*z)>85
    a=f(.096)
    assert (n-1)*(a*a/2-a**3/3)>85
    assert 8*10+4<85
    assert (n-1)*(f(.08)**2/2-f(.08)**3/3)<85 # old tolerance too narrow
    assert (1/(1-a)**2-1)/a<f(2.4)
    less('F variation',f(.501)*(f(.775)+2*a*a)/(1-a)**2,.487)
    v=up(f(4.15))+f(2.4)*f(2.95)*f(1.33)/141+2*f(1.33)**2/(1-a)**2/141
    less('v sd',up(F(n,n-1)*f(1.65))*f(.501)*v,1.38)
    less('v fourth norm',f(1.14)*f(.501)*(f(2.95)+2*a*f(1.33))/(1-a)**2,2.25)
    assert f(1.14)**4>f(1.65)*F(n,n-1)**2
    less('root sd',f(1.38)*f(2.02)/f(1.98)+eps,1.42)
    less('root fourth norm',f(2.25)+f(1.42),3.7)
    less('max shift',f(.487)+f(1.42)/141,.5)
    less('P regular',f(.51)*f(1.42)**2+f(.4)*f(3.7)**2*f(1.42)/141+eps,1.1)
    assert f(.85)*f(3.7)**2+F(1,141)<12
    assert f(1.7)*f(3.7)<f(6.3)
    # Section 4
    less('total p',f(1.1)/(1-up(f(1.1)/f(.4)/k)),1.14)
    h0=f(1.5)
    less('l vector',h0/2+up(2*h0+h0*h0/4),2.64)
    less('l sum',h0/282+up(2*h0+h0*h0*t/4),1.75)
    less('b',f(1.015)*f(2.64)+f(1.14)/f(.49),5.2)
    v=f(.75)
    q1,Q1=rel(0,0,v);m,M=rel(1,2,v)
    assert m/Q1**2>f(.997)
    less('ell big range',rel(1,1,v)[1]/(v*q1),1.34)
    less('y2 big range',2*rel(2,0,v)[1]/(v**2*q1),3.6)
    less('y3 big range',6*rel(3,0,v)[1]/(v**3*q1),14.4)
    less('local',f(1.25)*(f(.25)*(f(1.25)*f(3.6)+f(7.2)*eps)+f(3.6)),6)
    less('far',1+(f(1.84)/63+f(1.5)*eps)/(f(.25)-F(1,63)-6*eps),1.14)
    assert F(20,141)+3*f(1.14)*eps<f(.15)
    assert f(1.14)*f(2.64)+f(.15)<f(3.16)
    assert f(1.14)*f(1.75)+f(.15)<f(2.15)
    less('pair',f(1.6)*up(f(3.16)**2+f(2.15)**2),6.12)
    less('score bound',f(6.12)**2*(f(3.1)+f(2.1)*11*eps)/f(.98)+(f(6.2)+66*eps)**2*t,121)
    less('U',f(2.26)+f(5.3)*(f(6.2)+66*eps)*eps,2.31)
    less('q',up(f(6.12)**2+10*t+f(1.01)*f(27.72)),8.2)
    hh=up(12*eps/d)*f(8.2)
    less('Hellinger',hh,.503)
    assert f(.503)*up(1+f(1.5)**4)<f(1.25)
    assert f(1.875)*f(12.3)**2*eps/d<f(.089)
    assert 2*rel(2,2)[0]/Q/(1+5*eps)**2*(1-t**7)>f(1.99)
    assert up(f(1.65)/f(.98))<f(1.32)
    assert up(24*eps/f(1.6))*f(1.5)<f(.092)
    assert f(.092)*up(1+f(1.15)**2)<f(.15)
    assert up(2*f(1.65)*f(2.15)/f(1.6))*f(1.5)/(1-t)<f(3.3)
    assert (f(.51)*f(3.3))**2*f(2.1)/(4*(f(.49)*f(.996)-f(.24)))<7
    assert f(.51)*f(5.2)/f(.98)<3
    # Section 6
    less('sample W',up(2+(f(.775)+2*a*a)/(1-a)**2),1.73)
    less('max Z',f(.78)/(1-a)/63,.014)
    less('B',f(1.73)/f(.986)**2,1.78)
    less('e',11*f(1.73)**2*eps/f(.986)**2,.009)
    assert f(.991)*f(.986)**2*f(1.019)**2>1 and f(.507)**2*f(.991)**3>f(.25)
    assert f(1.019)+f(.507)*f(1.78)<f(1.95)
    gap=f(.019)+f(.507)*(f(2.4)+f(2.64)+2*f(1.73))/(f(.986)**2*141)
    less('M error',gap,.051)
    assert F(1,1)/f(1.6)-f(.051)-t**3-f(1.051)*f(1.32)*f(12.3)*eps/f(.2)>f(.55)
    assert f(1.78)**2+f(1.78)<f(5.2)
    # Section 7
    assert 2*expu(f(2.66))<100
    less('rare',23*f(.2)/n/f(.98),.1)
    less('mixed',f(1.32)*f(6.3)*f(1.95)*f(1.87),30.4)
    less('reverse',expu(f(.089)),1+f(.089)*f(1.06))
    less('entropy',f(1.1)*f(1.875)*f(1.06),2.2)
    assert f(.24)-f(25.2)/141-20*eps-t>f(.05)
    for charge,qmax,price,need in [(3,f(12.3),41,43),(7,1,46,140)]:
        loss=f(30.4)+f(4.5)+f(2.2)+f(.1)+f(1.10)*charge
        gain=k*f(.8)*f(.39)*f(.55)**2/(2+f(.55)*qmax)
        less('loss',loss,price)
        less('gain',F(need),gain)
        if charge==3:assert gain*F(9,10)<loss
    # derivative sign in the sharp moment correction, identity tested on 5 points
    assert F(125,49)<f(2.56)
    for x in [F(i,5) for i in range(5)]:
        assert (3-4*x)*(1-x+2*x*x)-2*x*(1-x)*(-1+4*x)==3-5*x
    x=F(3,5)
    assert 1+4*x**3*(1-x)/(1-x+2*x*x)**2==F(125,98)
    print("PASS with tolerance and 90-percent gain controls")
if __name__=='__main__':check()
