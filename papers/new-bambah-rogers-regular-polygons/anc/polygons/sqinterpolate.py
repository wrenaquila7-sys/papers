"""Symbolic checks on the interpolation of charges and stationary lines."""
import sympy as sy
a,b,c,d,C,J=sy.symbols('a b c d C J')
x=[a,b,1-a,1-b];y=[c,d,1-c,1-d];cc=[C,J,1-C,1-J]
p=a+b-1;u=a-b;v=c+d-1
t,g,h,k,l,r,eps=sy.symbols('t g h k l r e')
alpha=0;mu=2*(u/x[3]*cc[3]-u/x[0]*cc[0])
c0=alpha+1-2*C;c3=mu+1-2*cc[3]
def eq(A,B):
    diff=sy.factor(A-B)
    assert diff==0, diff
def F(s,X,Y):
    i=2 if s>0 else 1
    t=s*X
    return u*(t-X*X)+(1-t)*(2*y[i]-1)*Y+eps*((1-t)*(alpha if s>0 else mu)+t*(c3 if s>0 else c0))
def G(s,X,Y):
    t=s*Y
    return (p*(1-t)+u*Y)*X+eps*t*(c3 if s>0 else -c0)
def first(L):return sy.diff(L,eps).subs(eps,0)
def corner(i,A,B):
    return 2*x[i]*A+2*y[i]*B+1-2*cc[i]
def transfer(i,ax,px,qx,V):
    j=i^3
    return 2*(x[i]*(ax+px)+y[j]*V+u*(qx-ax))+1-2*((1-u/x[i])*cc[i]+u/x[j]*cc[j])
# horizontal . h=a_x+p_x, k=a_y, l=p_y, r=q_y, t=q_x-a_x
H=h; V=k+r; S=l-k
loss=eps*(H+V+S*t)-eps**2*H*V
P=G(1,eps*H,eps*S)+F(-1,t-1+eps*H,eps*(l+r))-F(1,t,eps*V)
eq(first(loss+P),(1-t)*corner(0,h,k+r)+t*corner(1,h,l+r))
eq(first(loss-P),(1-t)*corner(2,h,k+r)+t*corner(3,h,l+r))
# vertical . h=a_y+q_y, k=a_x, l=q_x, r=p_x, t=p_y-a_y
V=h; H=k+r; Q=l-k
loss=eps*(H+V+t*Q)-eps**2*H*V
for s in [-1,1]:
    P=G(1,eps*H,t)-G(-1,eps*(l+r),t-1+eps*V)-F(s,eps*Q,eps*V)
    eq(first(loss+P), (1-t)*(corner(0,H,h) if s==1 else transfer(0,k,r,l,h))+t*(corner(3,l+r,h) if s==-1 else transfer(3,l,r,k,h)))
    # For the negative sign pair the better branch pointwise. At the other endpoint its evaluation may be worse.
    if s==1:up=first(loss-P)
    else:dn=first(loss-P)
eq((1-t)*up+t*dn,(1-t)*corner(2,H,h)+t*corner(1,l+r,h))
print("EXACT horizontal, downward and averaged upward vertical interpolation")
# Remainder on the diagonal compared to V: separate D^2 and DE effects.
D,E=sy.symbols('D E')
for s in [-1,1]:
    eq(F(s,s*(1-D),E).subs(eps,0),u*D-u*D**2+(2*y[2 if s==1 else 1]-1)*D*E)
    eq(G(s,D,s*(1-E)).subs(eps,0),u*s*D+(p-u*s)*D*E)
print("EXACT the two corner formula expansions")
