"""Independent symbolic identities and exact finite permutation checks in the link estimate."""
import sympy as sy
from itertools import permutations
from fractions import Fraction as F
from math import factorial
def zero(v):
    assert sy.cancel(v)==0,sy.factor(v)
n,d=sy.symbols('n d',positive=True)
A,K,u,h,v,X,Q,a,b,m,s,z,g,y,L,C=sy.symbols('A K u h v X Q a b m s z g y L C')
ell=1-s
D=(n-1)/n
S=s/D
zero(1-(n*ell-S)**2/(n**2*ell)-S*(1+(1-S)/(n*ell)))
zero(2*(1-S)+1/(n-1)-1+(2*s-1)/D)
zero((1-a)*(a+b) - ((a+Q)+(1-a-Q)*b+X-(a+Q+v)**2)
     - ((2*a+b-1)*Q+Q**2+2*(a+Q)*v+v**2-X))
Y=u+2*m*v-X+v**2
zero(Y*(1+h*v)**2-(u+(2*m+2*h*u)*v-X+(1+4*h*m+h*h*u)*v**2
      +(2*h+2*m*h*h)*v**3-2*h*v*X+h*h*((v*v-X/2)**2-X*X/4)))
zero((1+2*h*v+h*h*v*v).diff(v,2)-2*h*h)
Fent=(1+h*v)**2*sy.log((1+h*v)**2)-(1+h*v)**2+1
zero(Fent.diff(v,2)-h*h*(4+2*sy.log((1+h*v)**2)))
zero((v**3-3*(b-v**3)/(d-1)+2*(1-3*b+2*v**3)/((d-1)*(d-2)))-
        d**2*(v**3-3*b/d+2/d**2)/((d-1)*(d-2)))
# X tilt of sum of squares in both representations
x=sy.Symbol('x', positive=True)
def moment(p):
    return sum(c*factorial(i)*factorial(j) for (i,j),c in sy.Poly(p,a,b).terms())/2
assert [moment((a-b)**2*(a*a+b*b)**k) for k in range(3)]==[1,16,552]
for j in [1,2]:
    M=1/x-2*j
    w=M+4-2*j
    b1=2*sy.rf(w,2)/(M+1)
    b2=4*(M+5)*sy.rf(w,4)/sy.rf(M+1,3)
    m1=(16*j+b1)/sy.rf(1/x+4,2)
    m2=(552*j+256*j*(j-1)+32*j*b1+b2)/sy.rf(1/x+4,4)
    p=1+x*(15-20*x) if j==2 else 1+x*(10-x*(27-20*x))
    q=1+x*(38+x*(475-x*(1378-840*x))) if j==2 else 1+x*(29+x*(253-x*(1117-x*(1546-840*x))))
    e=(1+4*x)*(1+5*x)*(1 if j==2 else 1-x)
    f=(1+6*x)*(1+7*x)
    zero(m1/x-1-p/e);zero(m2/x**2-2*m1/x+1-q/(e*f))
    assert sy.cancel((m2/x**2-2*m1/x+1)-(q+x**4)/(e*f))!=0
print("symbolic checks and sign/polynomial controls pass")
for n in [5,6,7]:
    d=n-1
    raw=lambda i,j: (min(i,j)*7-max(i,j)**2+5*i*j)%19-10
    avg=F(sum(raw(i,j) for i in range(n) for j in range(n) if i!=j),n*d)
    U=[[raw(i,j)-avg if i!=j else F(0) for j in range(n)] for i in range(n)]
    beta=[F((i+1)**2,d*(d+1)*(2*d+1)//6) for i in range(d)]
    b=sum(z*z for z in beta); b3=sum(z**3 for z in beta)
    sig=sum(z*z for r in U for z in r)/(n*d)
    row=[sum(r)/d for r in U]
    rho=sum(z*z for z in row)/n
    s2=[sum((z-row[i])**2 for j,z in enumerate(r) if j!=i)/d for i,r in enumerate(U)]
    m3=[sum((z-row[i])**3 for j,z in enumerate(r) if j!=i)/d for i,r in enumerate(U)]
    alpha=(d*b-1)/(d-1)
    skew=F(d*d,(d-1)*(d-2))*(b3-3*b/d+F(2,d*d))
    m=[F(0)]*6
    for i,*o in permutations(range(n)):
        v=sum(U[i][j]*z for j,z in zip(o,beta))
        X=sum(U[j][k]*z*w for j,z in zip(o,beta) for k,w in zip(o,beta))
        m=[a+b for a,b in zip(m,[v,X,v*v,v*X,v**3,X*X])]
    w,q,v2,vx,v3,xx=[z/factorial(n) for z in m]
    assert w==q==0
    assert v2==alpha*sig+(1-alpha)*rho
    assert vx==2*(b-b3)*(d*rho-sig)/(d-1)+(1-3*b+2*b3)*2*(sig-2*d*rho)/((d-1)*(d-2))
    assert vx<=2*b*d*rho/(d-1)
    assert xx<=2*b*b*sig+4*b*d*rho/(d-1)+2*sig/((d-1)*(d-2))
    assert v3==sum(e**3+3*alpha*e*r+skew*p for e,r,p in zip(row,s2,m3))/n
    assert v3!=sum(e**3+3*alpha*e*r-skew*p for e,r,p in zip(row,s2,m3))/n
    print(n,'permutations',factorial(n),'pass with opposite skew sign refused')
print('PASS')
