"""Optional independent algebra audit for the signed transfers and continuation.
Uses SymPy. All inputs to the equalities are rational functions.
"""
import sympy as S
from itertools import product,combinations
from math import factorial as fact, prod
if not __debug__:
    raise RuntimeError("Enable assertions")
R=S.Rational
def same(left,right):
    dif=S.cancel(left-right)
    assert dif==0,dif
def moment(x,n):
    d=2 if len(x)==3 else 3
    ed=list(combinations(range(d+1),2))
    return R(fact(d)*4**n,fact(d+2*n))*sum(
        prod(x[h] for h in terms)*
        prod(fact(sum(i in ed[h] for h in terms)) for i in range(d+1))
        for terms in product(range(len(x)),repeat=n))
# Triangle transfers and triangle moments
x=S.symbols('x:3')
s=sum(x)/3
w=sum((t-s)**2 for t in x)
Y=4*prod(x)/(3*s*s-2*w)
e=Y-4*s/3
ell=[t*(3*s-2*t)/(3*s**2-2*w) for t in x]
same(sum(ell),1)
same(sum(a*t for a,t in zip(ell,x)),s-3*e/2)
same(sum(a*(t-1)**2 for a,t in zip(ell,x)),(s-1)**2+e*(3-15*s/4)+w/2)
same(e*(3*s*s-2*w),2*s*w/3+4*prod(t-s for t in x))
r=S.symbols('r:3')
sub={t:l*l for t,l in zip(x,r)}
# sqrt(Y/3)*L=2*product(r)/(3*s^2-2*w)
same(sum(a.subs(sub)/l for a,l in zip(ell,r)),2*prod(r)/(3*s**2-2*w).subs(sub)+1/sum(r))
C2,C3=R(16,15),R(124,105)
same(moment(x,2)/C2-1-2*(s-1),(s-1)**2+w/12)
same(moment(x,3)/C3-1-3*(s-1),(s-1)**2*(s+2)+(3*s*s*e+(9*s-2*Y)*w)/31)
print("PASS triangle transfers and moments")
# The two pairs of faces in section 4.
P,Q,d,f,M,N=S.symbols('P Q d f M N')
X,Z=S.symbols('X Z')
def pair(u):
    return ((1+u*P*d)*(1-Z)+u*M*X)/(2*(P+u*d))
p=P*(1-d**2)/(P**2-d**2)
same(pair(1)+pair(-1),p*(1-Z)-d*M*X/(P**2-d**2))
A=P**2/(P**2-1)
u=d*(P**2-1)/(P*M)
same((p*u-d*M/(P**2-d**2)).cancel().as_numer_denom()[0].subs(M**2,(P**2-1)*(1-d**2)),0)
same((1/P-p*(1+u*u)).subs(M**2,(P**2-1)*(1-d**2)),0)
same((A*u),P*d/M)
same(((1-P**2*d**2)/M**2-(A-1-A*u*u)).subs(M**2,(P**2-1)*(1-d**2)),0)
A,B,u,v,p,q,c=S.symbols('A B u v p q c')
X=-2*(A*u-c*B*v)/(1-c*c)
Y=-2*(B*v-c*A*u)/(1-c*c)
Z=(B-A-B*v**2+A*u**2)/(1-c*c)
same(p*(1-Z-u*X)+q*(1+Z-v*Y),p+q+((A-B)*(p*(1+u*u)-q*(1+v*v))+(p*B+q*A)*(u*u+v*v-2*c*u*v))/(1-c*c))
print("PASS signed-distance lemma algebra")
# Tetrahedron polynomial averages (simplex monomial integrals).
k,j,p,q,d,f,g=S.symbols('k j p q d f g')
m=k-j
y=3*k/2
xs=[m+p+d,m+q+f,m-p-q+g,m-p-q-g,m+q-f,m+p-d]
P=p*p+q*q+(p+q)**2
Q=d*d+f*f+g*g
T=p*d*d+q*f*f-(p+q)*g*g
areas=[]
for i in range(4):
    v=[x for edge,x in zip(combinations(range(4),2),xs) if i not in edge]
    areas.append(sum(v)**2-2*sum(t*t for t in v))
same(sum(areas)/12,m**2-(2*P+Q)/3)
def trans(n,C):
    return ((3+2*n)*moment(xs,n)-2*n*y*moment(xs,n-1))/(3*C)-1-n*(k-2*j-1)
same(trans(2,C2),(k-1)**2+j*(4-17*k/4+13*j/4)+P/12+Q/4)
same(trans(3,C3),(k-1)**2*(k+2)+j*(6+(-210*k*k+327*k*j-148*j*j)/31)+((10*m-3*k)*P-4*p*q*(p+q)+(32*m-9*k)*Q+8*T-4*d*f*g)/31)
print("PASS tetrahedron transfers")
p,v,h=S.symbols('p v h')
D,G,L=-R(718,100),R(358,100),R(68,100)
b=R(3,2)
gamma=R(23,2)-v/p-2*h*(3*G+D-L)/(R(9,2)*p)
same((gamma+1)*(-R(9,2)*p)+b*(R(75,2)*p-3*v)+h*(2*L-2*D-6*G),0)
print("PASS continuation cancellation")
