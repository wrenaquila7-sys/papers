"""Exact identities for the first variation. 0,1,2,3 are ccw BL,BR,TR,TL."""
import sympy as s
a,b,c,d=s.symbols("a b c d")
X=[a,b,1-a,1-b];Y=[c,d,1-c,1-d]
u=X[0]-X[1];v=Y[0]-Y[3]
H,V,S,Q,D,E=s.symbols("H V S Q D E")
px,qy=s.symbols("px qy")
ax=H-px
ay=V-qy
weight={}
for i in range(4):
    k=i^1;j=i^3
    for r in [0,1]:
        w=X[i]*H+Y[i]*V+(X[i]-X[k])*(D-H-Q)/2
        if r and i in (0,3):
            w+=u*Q+(Y[j]-Y[i])*V
            ti=u/X[i]
            tj=u/X[j]
            goal=(1-ti)*(X[i]*ax+Y[i]*ay)+tj*(X[j]*(ax+Q)+Y[j]*qy)
            pos=X[i]*px+(Y[j]-(1-ti)*Y[i])*ay+(1-tj)*Y[j]*qy
        else:
            goal=X[i]*ax+Y[i]*ay
            pos=X[i]*px+Y[i]*qy
        assert s.simplify((w-goal-pos).subs(D,H+Q))==0
        weight[i,r]=w
for i in range(4):
    k=i^1;j=i^3;l=i^2
    def coeff(i,t,v=0):
        return s.diff(weight[i,v],t)
    for t in [H,V,S,Q,D,E]:
        assert s.expand(coeff(i,t)+coeff(l,t)-(1 if t==H or t==V else 0))==0
    assert s.expand(coeff(i,H)+coeff(j,H)-1)==0
    assert s.expand(coeff(i,S)-coeff(j,S))==0
    assert s.expand(coeff(i,V,1)+coeff(k,V,1)-1)==0
    assert s.expand(coeff(i,Q,1)-coeff(k,Q,1))==0
    for r in [H,S,D,E]:assert s.expand(coeff(i,r,1)-coeff(i,r))==0
print("EXACT all edge matches, endpoint coefficients, cross transfers")
