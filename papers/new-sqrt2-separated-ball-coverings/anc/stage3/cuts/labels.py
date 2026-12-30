"""Reprice the exact rational fan. Necessary degree constraints for all neighbouring fans."""
import os,sys
from pathlib import Path
from itertools import product
root=Path(__file__).resolve().parent
lib=root.parent.parent/'stage1'
os.chdir(lib)
sys.path.insert(0,str(lib))
import patches as p
from patches import A,J,Z,pi
os.chdir(root)
assert (root/'opp2.dat').read_bytes()==(root.parent.parent/'stage2/repair/opp2.dat').read_bytes()
p.n=0
p.k=n=6
four='--four' in sys.argv
word=(0,0,8,42,48,4) if four else (0,0,16,12,48,4)
def exact(s):
    x,y=map(int,s.split('/'))
    return A(x)/y
lines=[s.split('=')[1] for s in Path('cand4_rational.txt' if four else 'cand3_rational.txt').read_text().splitlines() if s and not s.startswith('#')]
a=exact(lines[0]);rho=(1-a*a).sqrt()
pts=[(Z,Z,-a),(Z,Z,a)]+[tuple(map(exact,s.split(','))) for s in lines[1:]]
def link(i):return 2+i%n
def dist(i,j):return sum((x-y)*(x-y) for x,y in zip(pts[i],pts[j]))
for i in range(8):
    for j in range(i):assert dist(i,j)>2
x,y,z=map(list,zip(*pts[2:]))
r=[(v*v+w*w).sqrt() for v,w in zip(x,y)]
d=[(r[i]**2+z[i]*z[i]-a*a)/(2*r[i]) for i in range(n)]
h=[(v/rho).acos() for v in d]
t=[]
for i in range(n):
    j=(i+1)%n
    assert x[i]*y[j]>x[j]*y[i]
    s=((x[i]*x[j]+y[i]*y[j])/(r[i]*r[j])).acos()
    assert abs(h[i]-h[j])<s<h[i]+h[j]
    t.append(s)
    q=(d[j]-d[i]*s.cos())/s.sin()
    assert d[i]**2+q*q<rho*rho
    for k in range(n):
        if k in (i,j):continue
        assert (d[i]*(x[i]*x[k]+y[i]*y[k])+q*(x[i]*y[k]-x[k]*y[i]))/(r[i]*r[k])<d[k]
assert 5<sum(t)<7 # positive cyclic azimuths force an exact multiple of 2*pi
e=[(h[i]+h[(i+1)%n]-t[i])/2 for i in range(n)]
b=[v-w for v,w in zip(h,e)]
geom=[p.geometry(i,J(3*a*a/2),list(map(J,b)),list(map(J,z)),list(map(J,e))) for i in range(n)]
for i,(L,ang,Y) in enumerate(geom):
    assert all(A('.75')<v.v<A('1.5') for v in L)
    assert a*r[i]*r[(i+1)%n]*t[i].sin()>A('.25')
    assert all(A('.12')<v.v<pi-A('.12') for v in ang)
def left(m):return (m>>2&1)+2*(m>>5&1)
def right(m):return (m>>4&1)+2*(m>>3&1)
assert all(left(m)==right(word[i-1]) and not m&1 for i,m in enumerate(word))
def scores(path,lift=0):
    p.P=[[A(int(x))/10**8 for x in line.split()] for line in Path(path).read_text().splitlines()]
    costs=[{m:c.v for m,c in p.costs(*G,True).items()} for G in geom]
    if lift:
        for i,(L,ang,Y) in enumerate(geom):
            assert L[0].v<A('1.35375')
            high=0
            for T,t0 in zip(L,ang):
                if T.v>A('1.35375') and t0.v>pi/2:
                    high+=1
                else:
                    assert T.v<A('1.35375') or t0.v<pi/2
                    if lift==6:
                        if T.v>A('1.275126') and t0.v>A('1.70'):
                            high+=1
                        else:assert T.v<A('1.275126') or t0.v<A('1.70')
            if lift==6:
                assert L[0].v<A('1.275126') and high<=2
                p.k=4
                b4=p.costs(L,ang,Y,True)
                p.k=6
                t=ang[0].v
                l6=A('.8')*(t-pi/3)
                l4=A('.43')*(pi/2-t)
                bounds=p.refs(L[0],ang[0],True)[0]
                for m,val in costs[i].items():
                    if not m:continue
                    val=val.max(l6-l4+b4[m].v)
                    for bnd in bounds:val=val.max(l6-bnd.v)
                    costs[i][m]=val
            if high:
                surplus=Y.v+sum(p.refs(q,g,True)[1].v for q,g in zip(L,ang))
                assert surplus>0 and high<6
                gain=surplus/(6-min(lift,high))-surplus/6
                print("wedge",i,"count",high,"raw gain",gain.str(14))
                costs[i][0]+=gain
    # Store explicitly whether the word still agrees with the specified one.
    start={(j,j,0,True):Z for j in range(4)}
    for i,C in enumerate(costs):
        step={}
        for (j,k,v,ok),s in start.items():
            for m,c in C.items():
                if left(m)!=k:continue
                key=(j,right(m),v+(m!=0),ok and m==word[i])
                w=s+c
                step[key]=w if key not in step else step[key].min(w)
        start=step
    vec=[]
    for (j,k,v,ok),s in start.items():
        if j!=k:continue
        if not v:assert s>0
        else:vec.append((ok,5*s/v))
    exact=[s for ok,s in vec if ok]
    other=[s for ok,s in vec if not ok]
    assert len(exact)==1
    y=other.pop()
    for w in other:y=y.min(w)
    print(Path(path).name,'word',exact[0].str(20),'minimum other nonzero',y.str(18))
    print('raw B', *[costs[i][m].str(12) for i,m in enumerate(word)])
    if lift:assert y>A(".0001")
    return exact[0]
old=scores(root/'opp2.dat')
assert old<A('-.00268728')
assert scores(root/'opp2.dat',1)>A('.0001')
assert scores(root/'opp2.dat',5)>A('.0001')
print('fan coordinates' ,*[v.str(12) for v in [3*a*a/2,*b,*z,*e]])
for i,(L,ang,Y) in enumerate(geom):
    gg=[p.refs(x,t,True)[1].v for x,t in zip(L,ang)]
    print(i,'a0',(Y.v+sum(gg)).str(10),'Y',Y.v.str(10))
    for x0,t0,g in zip(L,ang,gg):
        print('   ',x0.v.str(10),t0.v.str(10),g.str(10))
def test(name,j,k,end1,end2,angles,mark):
    half=dist(j,k).sqrt()/2
    R=(1-half**2).sqrt()
    def arc(i):
        s=(dist(i,j)+dist(i,k))/2
        z=(dist(i,j)-dist(i,k))/(4*half)
        b=(s-half**2-z**2).sqrt()
        assert z>0 or z<0
        return ((s/2-half**2)/(R*b)).acos(),int(z>0)
    h1,s1=arc(end1)
    h2,s2=arc(end2)
    B=h1+h2
    limit=(1/R).atan()
    lower=2*((1-1/(2*half**2)).sqrt()/(1/A(2).sqrt()+R)).atan()
    left=2*pi-sum(angles)

    # The last upper bound follows from the strict bound on each unknown angle.
    poss=[]
    for v in range(3,13):
        slots=v-len(angles)
        if left<slots*lower:break
        if left>B+2*(slots-1)*limit:continue
        poss.append(v)
    if name=="A1v1":
        if four:assert B<left<2*lower
        else:assert B<A("1.581")<A("2.080")<left<A("2.081")<A("2.438")<2*lower
        assert not poss
    if not poss:
        print(name,"IMPOSSIBLE left",left.str(15),"upper for 3",B.str(15),"lower for 4",(2*lower).str(15))
        return []
    def allowed(v):
        if v>12:return False
        slots=v-len(angles)
        for mid in product(range(2),repeat=slots-1):
            states=(s1,)+mid+(s2,)
            best=[Z]
            for i in range(slots):
                d=lower.max(A('.883')) if states[i]==states[i+1] else lower
                q=best[-1]+d
                if i:q=q.max(best[-2]+A('.950'))
                best.append(q)
            if not left<best[-1]:return True
        return False
    cond=[v for v in poss if (v==5)==bool(mark) and allowed(v)]

    print(name,'residual(deg)',(left*180/pi).str(8),'degrees',poss[0],poss[-1],'given word',*cond)
    return cond
for k in range(2):
    for i in range(n):
        angles=[geom[i-1][1][[4,3][k]].v,geom[i][1][[2,5][k]].v]
        limits=test(f'A{k}v{i}',k,link(i),link(i-1),link(i+1),angles,left(word[i])>>k&1)
for i in range(n):
    test(f'v{i}v{(i+1)%n}',link(i),link(i+1),0,1,[geom[i][1][1].v],word[i]>>1&1)

print('Final LOCAL rule')
assert scores(root/'opp2.dat',6)>A('.0001')
