"""Equation checks for the last angular strip."""
from fractions import Fraction as F
from math import isqrt, factorial
def f(x):return F(str(x))
def up(x):
    return F(isqrt(int(x*10**24))+1,10**12)
def ck(name,u,v):
    print(name,float(u),float(v))
    assert u<f(v)
def prove():
    n=35
    R=f(2.45);K=R*R
    A=(K-1)*F(n,n-1)
    assert A<f(5.15) and A/R<f(2.11)
    assert 1-A/n>f(.852) and 4*(1-F(3,n-1))>f(3.64)
    ck('delta',f(.158)+f(.0000015)*73,.159)
    ck('sum P first',f(.159)/(1-up(f(.159)/f(1.4))),.241)
    ck('sum P',f(.159)/(1-f(.241)/f(5.6)),.167)
    ck('b',up(f(.159)*f(.96)*f(.26)/f(.55))+f(.167)/f(.55)/4,.36)
    a=up(F(35,33))
    ck('T2',a+f(.36)+up(F(1,n))+f(.67)*up(2)*(f(.96)+f(.36)*up(F(1,n))),2.60)
    ck('T4',up(up(5))*a+f(.36)+up(F(1,n))+f(.67)*up(up(24))*(f(.96)+f(.36)*up(F(1,n))),4.3)
    ck('bar b',f(.005)+4*f(.26)*f(.159)/f(.55)/n,.02)
    ck('large q cost',f(1.5)*f(2.6)**2/f(.2)**2+2*f(2.6)/f(.2),310)
    ck('Hellinger',1/up(f(7.28))+f(1e-10),.371)
    ck('comparison factor',up(24)*f(.371)*f(.20),.364)
    ck('q-star',f(.364)*up(1+f(1.5)**4),1.25)
    ck('r_D',f(1.5)*F(35,34)/(f(.87)-f(.36)*up(F(1,n))),2)
    ck('entropy',f(2.5)/(2*f(3.64)),.35)
    ck('h2 squared',f(1.5)**2/f(.7)/f(3.64),1)
    ck('h4 fourth',f(1.5)**4*12/f(.7)/f(3.64)**2,f(1.7)**4)
    g=2*f(.371)*2*f(4.64)*up(up(12))*f(1.5)/f(.97)+3/f(.97)
    ck('g mixed',g,25)
    ck('L mixed',f(.35)*f(1.5)*f(2.8)**2+f(4.5)+3*f(4.64)*f(1.7)*f(1.5)/f(1.90),30)
    r=up(f(.13)*f(2.002))+(f(.0001)+f(.22)*f(.002))*up(f(500.5))
    ck('price',r,.523)
    z=f(.523)**2/(4*f(.22)*f(.78)*f(.479))
    cl=f(.00031)*f(500.5)
    ck('U price',z,.831938)
    assert cl==f(.155155)
    ck('sum of costs',z+cl,.987093)
    assert (f(.523)**2/(4*f(.22)*f(.78)*f(.479))+f(.001)*f(500.5))>1
    print('old price plus new loss refused')
if __name__=='__main__':prove()
def others():
    def atan(n):
        a=sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(24))
        return a,a+F(1,49*n**49)
    p0,p1=atan(5);q0,q1=atan(239)
    l=16*p0-4*q1;h=16*p1-4*q0
    pi=f('3.14159265358979323846')
    sq=f('1.25331413731550025120788')
    e=f(1e-19)
    assert pi-e<l<h<pi+e
    assert 2*(sq-e)**2<l<h<2*(sq+e)**2
    assert F(1,2**63)+e<f(2.9e-19)
    assert f(1.51)*(1+1/f(1.94))/(1-F(1,30))<f(2.4)
    assert 1/(1-F(25,280))<f(1.1)
    # gamma corrections use actual printed values for residuals and m-functions
    m=f(.38);b=f(2.11)
    r=f(1.1)/m
    a=2/m+r*r
    t0=f(1e-11);t1=f(2e-10);t2=f(3e-8)
    u0=f(3e-11);u1=f(4e-9)
    ck('F0',t0/m,3e-11)
    ck('F1',(t1+b*r*t0)/m,7e-10)
    ck('F2',(t2+2*b*r*t1+b*b*(a+r*r)*t0)/m,1e-7)
    ck('g0',(u0+r*t0)/(2*m),9e-11)
    ck('g1',(u1+r*t1+a*b*t0+(u0+r*t0)*r*b)/(2*m),8e-9)
    ck('j1',(f(6e-10)+b*r*f(2e-11))/m,2.1e-9)
    # right tail
    x=f(3.25);R=f(2.45)
    arg=f(.48)*x*x
    assert f(.055)*F(33,35)*sum(arg**j/factorial(j) for j in range(24))>8
    assert 8-f(5.50001)/x-f(1.40001)*R>f(2.8)
    assert 6*(8-f(1.01)/x-f(.78)*R*(1+f(.83)/x))>31
    assert f(1.4)*R*(f(.83)/x+f(.22))+f(1.405)/x<f(2.1)
    assert f(.13)*f(2.8)*31>f(2.1)**2
    assert 50*f(2.8)*31>R**2
if __name__=='__main__':others()
