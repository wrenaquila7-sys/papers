"""Single evaluation proving that the n=33 entry 0.69 is too small."""
from flint import arb as R,ctx
from math import exp
ctx.prec=192
ctx.threads=1
H,S=8192,2**256
lo=[0]*H+[(3*H-i)*S//i for i in range(H,3*H+1)]
for n in range(2,34):
    end=(n+2)*H
    cut=(3 if n%2 else 2)*H
    start=(1 if n%2 else 2)*H
    fl=[0]*(end+1)
    total=0
    for i in range(end-1,cut-1,-1):
        total+=lo[i-H+1]     # right Riemann sum for a decreasing integrand
        fl[i]=total//i
    for i in range(start,cut):
        fl[i]=total//i
    lo=fl
def scale(i):
    s=i/H
    return exp(max(2,s))*(s/3 if s>3 else 1)
idx=max(range(H,len(lo)),key=lambda i:lo[i]*scale(i)) # choose a witness only
s=R(idx)/H
h=(-s).exp()*3/s if s>3 else (-s.max(R(2))).exp()
c=(R(lo[idx])/(S*2*R(2).exp()*h))**(R(1)/32)
assert c>R('.69')
print('s=',idx,'/',H,'lower witness expression for c33',c.str(18))
