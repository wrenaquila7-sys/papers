"""Diagnostic comparisons only. No high precision floating-point assumption
from this file is used in the proof. Run in code/ after make tests.
"""
import bisect
from fractions import Fraction as F
import itertools
import json
import subprocess
import mpmath as mp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.mp.dps = 85


def interval(q):
    return next(q), next(q)


def inside(x, pair):
    lo, hi = pair
    assert lo <= x <= hi, (lo, x, hi)


def arithmetic(q):
    x, y = interval(q), interval(q)
    for fn in (F.__add__, F.__sub__, F.__mul__, F.__truediv__):
        pair = interval(q)
        for a,b in itertools.product(x,y):
            inside(fn(a,b),pair)
    square = interval(q)
    lo, hi = interval(q)
    assert lo >= 0
    for v in x + ((F(0),) if x[0]<=0<=x[1] else ()):
        inside(v*v,square)
        inside(abs(v),(lo*lo,hi*hi))
    inside(x[0]/y[0],interval(q))


def trig(q):
    t = interval(q)[0]
    for v in [mp.sin(2*t),mp.cos(2*t),mp.atan(t/4),mp.atan(t)]:
        inside(v,interval(q))


with open('../frozen/cert32_C.json') as f:
    data=json.load(f)
X = list(map(mp.mpf,data['theta_knots']))
Y = list(map(mp.mpf,data['s_knots']))
H, L = mp.mpf(data['lam6']), mp.mpf(data['lam5'])
kap = mp.mpf(data['kappa'])
m = mp.mpf(data['mstar'])
G = [data['nodes'][key] for key in ['HH','HL','LL']]


def slot(x,knots):
    i=bisect.bisect_right(knots,x.real)-1
    if i+1 >= len(knots):
        return i-1,mp.mpf(1)
    return i,(x-knots[i])/(knots[i+1]-knots[i])


def coupling(e,theta,s):
    sign = -1 if s.real < 0 else 1
    i,f = slot(theta,X)
    j,g = slot(sign*s,Y)
    a = G[e]
    return (sign/mp.mpf(data['node_scale']))*(
        (1-f)*(1-g)*a[i][j]+f*(1-g)*a[i+1][j]+
        (1-f)*g*a[i][j+1]+f*g*a[i+1][j+1])


def terms(r,a):
    R=2*mp.atan(r)
    t=2*mp.asin(mp.sin(R)*mp.sin(a))
    s=mp.tan(R)*mp.cos(a)/mp.cos(t/2)
    delta=mp.atan(mp.cot(a)/mp.cos(R))-(mp.pi/2-a)
    v=mp.tan(t/2)*s/3
    return [t,s]+[v-((2-e)*H+e*L)*delta-coupling(e,t,s) for e in range(3)]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def direct(r,angles):
    # Use polar vertex projected onto the signed edge direction, and the
    # actual tangent-plane angles at contacts, without using delta.
    R=2*mp.atan(r)
    vertex=(0,0,1/mp.cos(R))
    p=[(mp.cos(a)*mp.sin(R),mp.sin(a)*mp.sin(R),mp.cos(R))
       for a in (0,2*angles[2],-2*angles[1])]
    lengths, offsets, corners=[],[],[]
    for i in range(3):
        a,b,c=p[i],p[i-2],p[i-1]
        lengths.append(mp.acos(dot(b,c)))
        n=cross(b,c)
        assert dot(n,a)>0
        offsets.append(dot(n,vertex)/mp.sqrt(dot(n,n)))
        u,v=cross(a,b),cross(a,c)
        corners.append(mp.acos(dot(u,v)/mp.sqrt(dot(u,u)*dot(v,v))))
    tau=sum(s*mp.tan(t/2) for s,t in zip(offsets,lengths))/3
    out=[]
    for k,shape in enumerate(('HHH','LHH','HLL','LLL')):
        slack=tau-m-kap*(k-1)/5
        for i,char in enumerate(shape):
            slack -= L*(corners[i]-2*mp.pi/5) if char=='L' else H*(corners[i]-mp.pi/3)
            e=int(shape[i-1]=='L')+int(shape[i-2]=='L')
            slack -= coupling(e,lengths[i],offsets[i])
        out.append(slack)
    return out


def triangle(q,n,idx):
    lo,hi=interval(q)
    r=lo if lo==hi else mp.mpf('0.415236323')
    angles=[mp.pi*i/n for i in idx]
    vals=[]
    for a,i in zip(angles,idx):
        refs=terms(r,a)
        if 2*i!=n:
            h=mp.mpf('1e-29')
            dr=[v.imag/h for v in terms(r+mp.j*h,a)]
            da=[v.imag/h for v in terms(r,a+mp.j*h)]
        values=[interval(q),interval(q)]
        derivatives=[(interval(q),interval(q)),(interval(q),interval(q))]
        for _ in range(3):
            values.append(interval(q))
            derivatives.append((interval(q),interval(q)))
        for j,v in enumerate(refs):
            inside(v,values[j])
            if i*2!=n:   # avoid numerical differentiation at s=0
                inside(dr[j],derivatives[j][0])
                inside(da[j],derivatives[j][1])
        vals.append(values[2:])
    for k,expected in enumerate(direct(r,angles)):
        v=k*mp.pi*(2*L/5-H/3)-m-kap*(k-1)/5
        lower=upper=v
        for j in range(3):
            l=int((k==3) or (k==1 and j==0) or (k==2 and j>0))
            left,right=vals[j][k-l]
            lower+=left-l*(L-H)*angles[j]
            upper+=right-l*(L-H)*angles[j]
        inside(expected,(lower,upper))


rows=subprocess.run(['./tests'],text=True,stdout=subprocess.PIPE,check=True).stdout.splitlines()
counts={'arith':0,'trig':0,'tri':0}
for row in rows:
    kind,*items=row.split()
    counts[kind]+=1
    if kind=='tri':
        n,*idx=map(int,items[:4])
        items=items[4:]
    q=map(F if kind=='arith' else mp.mpf,map(float.fromhex,items))
    if kind=='arith':
        arithmetic(q)
    elif kind=='trig':
        trig(q)
    else:
        triangle(q,n,idx)
    assert next(q,None) is None
print(counts)
print('Exact fraction tests and 85-digit diagnostic comparisons passed')
