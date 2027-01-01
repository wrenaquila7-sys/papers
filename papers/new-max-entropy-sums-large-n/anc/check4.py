"""High precision row comparisons in main.tex.
Uses run lengths, never an array of size r. In interval mode R is just the
denominator of breakpoints in a piecewise constant density. Requires mpmath.
"""
from mpmath import mp
from math import comb
from collections import defaultdict
mp.dps=200
d=mp.mpf
def H(v):return -sum(t*mp.log(t) for t in v if t)
def mass(j,p):return [comb(j,k)*p**k*(1-p)**(j-k) for k in range(j+1)]
def KL(P,Q):return sum(q*mp.log(q/u) for q,u in zip(P,Q) if q)
def close(x,y,where):
    assert abs(x-y)<mp.mpf('1e-185'),(x,y,x-y,where)
def run(n,r,grid,scenario):
    m=n-1
    h={j:H(mass(j,d('.5'))) for j in (m,n)}
    hdiff=h[n]-h[m]
    B=h[m]+mp.log(1+grid*mp.expm1(hdiff)/r)
    # Manipulate the core on at most two adjacent elementary cells.
    tilt=d('.1')/n
    wref=mp.exp(h[n]-B)
    lam=d('.5') if scenario in [0,3] else d('.61')
    if grid:
        back=mp.exp(h[m]-B)
        spike={} if scenario in [0,3] else {1:tilt,2:-tilt}
        a0=wref
    else:
        back=d(1)
        spike={} if scenario in [0,3] else {0:tilt,1:-tilt}
        a0=d(0)
    # In cases 4 and 5 the harmonics at +/-r/4 cancel against one or two
    # ordinary zeros. The residue law is exactly uniform despite the modulation.
    harmonics=scenario>=4
    if harmonics:
        pattern=list(map(d,['1.32','1.53','.68','.47']))
        spike={}
        if grid:a0=pattern[0]
    # Displacements of length 1/r, 2/r, and occasionally a distant tail.
    # {-} and {+} have different movement laws even when nearly balanced.
    trials=[]
    if scenario==1:
        trials.append({0:d('.5'),r-1:d('.5')})
        trials.append({1:d('.5'),r:d('.5')})
    elif scenario==2:
        trials.append({0:d('.26'),2:d('.24'),r:d('.5')})
        trials.append({0:d('.5'),r-1:d('.14'),r:d('.36')})
        z=1/mp.sqrt(r)
        trials.append({0:d('.5'),r-r//4:z,r:d('.5')-z})
    elif scenario==3:
        z=mp.mpf('1e-26')
        trials.append({0:d('.5')-z,1:z,r:d('.5')})
    elif harmonics:
        trials.append({0:d('.5'),r-2:d('.5')})
        if scenario==5:trials.append({2:d('.5'),r:d('.5')})
    # X is the ordinary sum in grid units, with r-independent sparse costs.
    p0=mass(m-len(trials),d('.5'))
    x={k*r:q for k,q in enumerate(p0)}
    for law in trials:
        out=defaultdict(lambda:d(0))
        for j,t in x.items():
            for k,q in law.items():out[j+k]+=t*q
        x=dict(out)
    pm=sum(d(z)*q/r for z,q in x.items());p=pm/m
    a=d(2)/(n+1)
    q={m:p,n:(pm+d('.5'))/n}
    law={j:mass(j,q[j]) for j in (m,n)}
    D={j:[-mp.log(u)-h[j]-a*((k-j*q[j])**2-d(j)/4) for k,u in enumerate(law[j])] for j in (m,n)}
    # Lebesgue-uniform score and its convex interpolation, computed directly.
    unif=sum(t*(D[m][z//r]+(D[m][z//r+1]-D[m][z//r])*d(z%r)/r if z%r else D[m][z//r]) for z,t in x.items())
    assert unif<=H(law[m])-h[m]+a*m*(p-d('.5'))**2+d('1e-185')
    # The output K-law times row weight is constant inside each cell below.
    cuts={0,r}
    if grid:cuts.add(1)
    for j in x:
        cuts.add(j%r)
        if grid:cuts.add(j%r+1)
        for y in spike:
            cuts.add((y+j)%r);cuts.add((y+j)%r+1)
    cuts=sorted(cuts)
    Z=ht=Dres=vs=avg_h=raw_score=d_base=d_zero=d_kl=d_proj=d_square=d_ref=d_h=0
    cells=[]
    for lo,hi in zip(cuts,cuts[1:]):
        if harmonics:
            for j in range(lo,min(lo+4,hi)):
                cells.append((j,1+(hi-1-j)//4))
        else:cells.append((lo,hi-lo))
    for left,count in cells:
        j=n if grid and left==0 else m
        prob=[d(0)]*(j+1)
        for i,t in x.items():
            z=i%r
            k=i//r+int(z>left)
            u=(left-z)%r
            if grid and u==0:
                prob[k]+=t*(1-lam)*a0
                prob[k+1]+=t*lam*a0
            else:prob[k]+=t*(pattern[u%4] if harmonics else back+spike.get(u,0))
        f=d(count)/r
        w=sum(prob)
        if harmonics:close(w,1,'zero ordinary factor')
        if not w:continue
        P=[t/w for t in prob]
        M=sum(i*t for i,t in enumerate(P))
        v=sum((i-M)**2*t for i,t in enumerate(P))
        W=w*f
        Z+=W;ht+=f*H(prob);Dres+=W*mp.log(w);vs+=W*v
        avg_h+=W*h[j]
        d_square+=W*(M-j*q[j])**2
        d_base+=W*sum(P[k]*D[m][min(k,m)] for k in range(j+1))
        if j==n:d_zero+=W*sum(P[k]*(D[n][k]-D[m][min(k,m)]) for k in range(j+1))
        shifted=mass(j,M/j)
        matched=KL(P,shifted);projected=KL(shifted,law[j])
        assert projected+d('1e-185')>=2*(M-j*q[j])**2/j
        close(matched+projected, KL(P,law[j]),"Pythagorean split")
        d_kl+=W*matched;d_proj+=W*projected
        # Independently compute raw score and KL for the reference output.
        target=mass(j,p if j==m else (pm+lam)/n)
        raw_score+=W*sum(P[k]*(-mp.log(target[k])-h[j]) for k in range(j+1))
        d_ref+=W*(KL(P,target)+mp.log(w)-h[j]+B)
        d_h+=W*H(P)
    close(Z,1,"mass")
    close(ht+Dres,d_h,"conditional entropy")
    close(ht-B,raw_score-d_ref,"reference divergence")
    close(d_h,avg_h+d_base+d_zero+a*(vs+d_square-d(m)/4)-d_kl-d_proj
              -a*(avg_h-h[m])/hdiff/4,"quadratic subtraction and longer row")
    gap=B-ht
    if scenario:
        assert gap>d('1e-178')
        if not harmonics:assert gap*r*n<100
    else:close(gap,0,"equality")
    return gap*n*(1 if harmonics else r),len(cells)
cases=cells=0
for grid in (False,True):
    for n,r in ((8,10000),(16,10**26),(24,10**90)):
        summary=[]
        for i in range(6):
            gap,count=run(n,r,grid,i)
            summary.append(mp.nstr(gap,6) if i else '0')
            cases+=1;cells+=count
        print("grid" if grid else "interval","n",n,"denominator 10^"+str(len(str(r))-1),"n*denominator*gap",*summary[:4],"n*gap (oscillatory)",*summary[4:])
print('FLOAT',cases,'complete systems,',cells,'cells at',mp.dps,'decimal digits. All row and entropy identities passed, including extremizers.')
