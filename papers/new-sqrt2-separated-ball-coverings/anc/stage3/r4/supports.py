"""Run in stage3. Inventory of extended price lines and finite table checks."""
import re
from flint import arb as A,ctx
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
if not __debug__:raise RuntimeError
ctx.prec=192
def read(p):return Path(p).read_text()
def lines(s):return [l.strip()for l in s.splitlines()]
def contain(s,*args):
    for a in args:assert a in s,a
raw=[[int(x)for x in re.findall('-?[0-9]+',row)]for row in read('../stage1/prices.h').splitlines()[1:-1]]
assert len(raw)==7 and all(len(w)==31 for w in raw)
# Everything through the line comparisons is scaled by 10^6, except C, by 10^9.
w0,w1,w2,_,w4,w5,w6=raw
h=[sum(t)for t in zip(w0,w1,w2)]
def dd(w,j):return (w[j-1]+w[j+1])-2*w[j]
assert h[18]==304853 and dd(h,18)==0
beta=A('.75').sqrt()*h[18]+288000*A('1.8').sqrt()
w3=[A(x)for x in raw[3]]
for j in (5,6,7):w3[j]=beta+(j-6)*228049
assert dd(w3,6).contains(0) # affine by identical symbolic beta
assert all(x>=0 for w in (w1,w2,w3,w4,w6)for x in w)
assert all(w[0]==0 for w in raw)
print('BCC knot 18 unclipped sum',h[17:20],dd(h,18),'knot 6 beta in millionths',beta.str(18),'offsets -228049,0,228049')
def support(w,i,l,r,sign=1):
    # At the two interpolation points equality is algebraic.
    for j in range(l,r+1):
        if j==i or j==i+1:continue
        gap=sign*(w[j]-w[i]-(w[i+1]-w[i])*(j-i))
        assert gap>=0,(j,i,gap)
def block(w,l,r,sign=1):
    assert all(sign*dd(w,j)>=0 for j in range(l+1,r))
    for i in range(l,r):support(w,i,l,r,sign)
C=[45*x+12*y+45*z for x,y,z in zip(w0,w1,w2)]
for j in range(18,30):
    v=list(dd(w,j)for w in (w0,w1,w2))
    print('knot',j,'delta2 w012',*v,'clip intercept (1e-9)',12*v[1]+45*v[2],'at D=.045',dd(C,j))
assert dd(C,19)==-6624531 and dd(w0,19)==193118
assert 12*dd(w1,19)+45*dd(w2,19)==-15314841
print('crossing D',F(15314841,193118000),float(F(15314841,193118000)))
assert C[20]-(2*C[19]-C[18])<0 and C[18]-(2*C[19]-C[20])<0
for w in (w0,C):block(w,20,30)
assert w2[20]==138177 and all(w2[j]==0 for j in range(21,31))
print('lower segment supports over knots 20..30 all pass, both w0 and full at D=.045')
for a,b in [(0,2),(7,11)]:
    block(w3,a,b,-1)
    print('w3 upper supports',a,b,'delta2',[dd(w3,j).str(14)for j in range(a+1,b)])
# majorant of r from both lines, including the non-tabulated kink
cap=F(3,4)+F(83,700)
X=[F(30+j,40)for j in range(31)]
assert X[4]<cap<X[5]
for x in X+[cap]:
    m=min(F(83,100),7*(x-X[0]))
    assert 0<=m<=F(83,100) and m<=7*(x-X[0])
assert 7>0
print('ramp kink',cap,'slopes 7,0. Both lines majorize by min.')
# Exact tabular inequalities also used without extrapolating a single segment.
for j in range(31):
    if j<=16:assert w0[j]<=0
    if j<=16 or j>=21:assert w1[j]==w2[j]==0
    if j>=19:assert w0[j]>=(-1 if j==19 else 0)
    if j>=22:assert w0[j]==w1[j]==w2[j]==0
    if j>=25:assert w4[j]==w5[j]==w6[j]==0
    if j<=3:assert w3[j]<=2*25000*j
    assert 4*max(0,-w0[j])<=5*w4[j]
    if j<=17:assert h[j]<=0
    if 17<=j<=20:assert w4[j]==850000 and h[j]<=670000
assert 40*raw[3][1] < 10**6 and -40*w0[1]<=7*10**6 and w4[1]*40<=7*10**6
assert 7*A.pi()*A('.0044')<A('.1') and 2*A.pi()/3*A('.000002')<A('.00001')
print('SIX/UPPER/FLAT/FOUR omission, constant and short-segment bounds pass')
# For RINGS and optional WEAK the upper envelope chord dominates the affine
# 7w3/6 by endpoints. For its other branch it dominates the rising line
# through the cap cell and the constant thereafter.
for shift in (0,2):
    w=w3.copy()
    if shift:w[1]=A(0)
    M=[175000*min(5,max(0,j-shift))for j in range(31)]
    for i in range(30):
        for j in (i,i+1):
            if i<shift:assert M[j]==0
            elif i<shift+5:assert M[j]==175000*(j-shift)
            else:assert M[j]==875000>830000
            if j<=shift+1:assert 7*w[j]/6<=M[j]
    assert w[shift+1]*40<=(3220000 if shift else 2000000)
    print('RINGS envelope shift',shift,'30 subintervals, initial slopes verified')
assert raw[3][1]*200<3540000
# Check all residual branch slopes for the two versions of charge.
for name,w in [('w0',w0),('w1',w1),('w2',w2),('w3',w3),('w4',w4),('7w3/6',[7*x/6 for x in w3])]:
    slopes=[40*abs(A(v)-u)/10**6 for u,v in zip(w,w[1:])]
    m=max(t.upper()for t in slopes)
    assert m<(22 if name=='w1' else 20)
    print('max slope',name,m.str(12))
assert 22+16<100
# Require exact source patterns for all cross-knot uses, including pilot headers.
by=defaultdict(list)
def part(s,key,end):
    i=s.index(key);return s[i:s.index(end,i)]
ref=read('crisp/prices.h')
charge=part(ref,'J charge(','\n}')
clip=part(ref,'static J clip(','\n    }')
contain(charge,'-16*K,16*K','int(40*a/K)-29','int(40*b/K)-30','split(knot(k))','rat(83,700)','split(cap)','imax(hull(l,h),hull(r,u))','take(b);','pad(100)')
contain(clip,'hull(diff(a),diff(b))','for(auto k:{l,h})','r=hull(r,diff(k))','w.e+=r.h-c')
allheaders=sorted(Path('../stage2').rglob('prices.h'))+sorted(Path('.').glob('*/prices.h'))
for p in allheaders:
    s=read(p);d=str(p.parent)
    if 'J charge(' not in s:
        assert 'knots[' not in s and 'piece(' not in s,d
        by['no charge'].append(d);continue
    z=part(s,'J charge(','\n}')
    if 'knots[2][31]' in s:z=z.replace('if(j)','if(j==1)').replace('if(j&&','if(j==1&&')
    assert charge==z,d
    contain(s,'304853,1000000','228049,1000000','7*(x-3*K/4)','frac(83,100)')
    by['charge'].append(d)
    if 'static J clip(' in s:
        assert part(s,'static J clip(','\n    }')==clip,d
        by['with clip'].append(d)
    if 'rat(-2,1000000)' in s:by['constant'].append(d)
    accesses=[a for a in lines(s[s.index('J charge('):]) if 'knots[' in a]
    if not accesses:assert 'piece(' not in s and 'seg(' not in s,d
    else:
        contain(s,'#include "../r4/curvature.inc"')
        assert len(accesses)==1,d
        if 'auto six=' in s:
            by['full'].append(d)
            assert 'seg(18,19)' not in s
            contain(s,'halfpi.h+rup(45,1000)','x>=rup(1175,1000)',
                    'if(x<=knot(18)+1)take(v4,piece(17))',
                    'if(x<=knot(19)+1&&v>=knot(18))take(v4,piece(18))',
                    'if(x<=knot(20)+1&&v>=knot(19))take(v4,piece(19))',
                    'if(v>=knot(20))take(v4,piece(seg(20,22)))',
                    'line(2,i)*D+frac(12,1000)*line(3,i)+frac(45,1000)*line(4,i)',
                    'if(start==1&&v<=rup(1025,1000)-1)','six(seg(0,1))','six(seg(7,10))',
                    'for(int i=2;i<7;i++)if(x<=knot(i+1)+1&&v>=knot(i))take(v6,six(i))',
                    '7*(T[j]-J(3*K/4)):J(frac(83,100))')
        else:
            by['w0 only'].append(d)
            contain(s,'halfpi.h && T[j].lo()>=rup(1225,1000)','?20:21','T[j].lo()<rup(125,100)','piece(19)','min(u[a],v[a])','linearize(W0*D)')
assert by['full']==['crisp','keen','pace','roomy']
assert by['w0 only']==['pack','slice']
for k,v in by.items():print(k,len(v),*v)
for header in ['../stage1/four/bounds.h']:
    s=read(header)
    contain(s,'for(int i=0;i<=30;i++)','(K/40)','test(y,table[i])','test(u,left);test(v,right)','for(I r:cuts)','mx(7*table[k][3]/6')
    print(header,'bilinear residual at every knot, endpoint and angle cut')
contain(read('../stage1/four/fixed.h'),'1000000000000000LL')
assert 10**15%40==0
contain(read('../stage1/near4.py'),'sum(h[17]+h[19]-2*h[18] for h in raw[:3])==0',"m6=40*B('.228049')")
contain(read('../stage2/upper/check.cpp'),'for(int j=22;j<=30;j++)assert(data4[i][j]==0)')
contain(read('audit/zero.cpp'),'#include "../r4/ramp.inc"','7*(L[i]-J(q(3,4))) : J(q(83,100))')
contain(read('r4/curvature.inc'),'#include "ramp.inc"','45*delta2(0,i)+clips(i)>=0')
contain(read('../stage1/patches.py'),'for j in range(30)','g.union(m)','v.union(val)')
print('ZERO ramp, EQUAL knot hulls and PATCHES slope hulls pass')
print('PASS')
