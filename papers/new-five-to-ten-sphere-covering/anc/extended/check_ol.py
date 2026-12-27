"""Sign check for the displayed normalizer in the extended certificates.
Regenerate precisely the midpoint values used by verify_ext, jet order zero.
Only the quadratic terms are needed, using dimensions n, n-2, n-4.
"""
import os,sys,math
from fractions import Fraction as F
from pathlib import Path
HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME/'solver'))
n=int(sys.argv[1])
assert __debug__ and 22<=n<=30
P,J=(260,250) if n<=26 else (320,300)
if n==26:J=260
import iv
iv.P,iv.ONE=P,1<<P
iv.PI = iv._make_pi()
iv.TWO_PI, iv.HALF_PI = iv.PI * 2, iv.PI.divint(2)
import fast
fast.install()
from iv import cv
from orth3 import FamP
from jets import Jet
from pattern import load_or_make
from moments import base_values
from mom import Rec
pd=load_or_make(n,str(HOME/'pat'))
fam=FamP(n,F(-1,n),F(975,1000),J)
def test(s):
    a=1-F(n,n-1)*s
    aj=Jet.const(a,0)
    qn={m:tuple(Jet.const(u,0) for u in fam.QN(m,a)) for m in (n,n-2,n-4)}
    b=base_values(n,qn,aj)
    R=Rec(n,1-aj,b)
    inv0,inv1=(Jet.const(1,0)/z for z in b[n])
    dif=[]
    for A,dim in [('E',n*(n-3)//2),('L',n-1)]:
        l=[]
        for f,recip in ((R.m0,inv0),(R.m1,inv1)):
            g=sum(f(p)*recip*c for p,c in pd['quad'][A].items() if c)/dim
            x=g.c[0].mid_float()
            assert math.isfinite(x)
            l.append(x)
        dif.append((l[1]-l[0])/2)
    return min(dif)
top=F(400-416//n,400)
if n in [26,28,29,30]:
    top=F({26:385,28:386,29:387,30:387}[n],400)
count=0
mn=1.e9
for h,a,b in [(3200,F(35,100),F(1,2)),(1600,F(45,100),F(4,5)),(3200,F(75,100),top)]:
    for i in range(int(a*h),math.ceil(b*h)):
        val=test(F(2*i+1,2*h))
        assert val>1.e-6,(n,h,i,val)
        mn=min(mn,val)
        count+=1
assert count>1000
print('n',n,'covered d <= .049 through',top,'cells',count,'ol at least',mn)
