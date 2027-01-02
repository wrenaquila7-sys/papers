"""Exact check of the balanced list of Section 3, for all N=10^22 points
per coordinate. Bulk rectangles and anchored lines have disjoint supports.
Endpoint events encode actual 1D arrays, not hashes. Weight units 1/4096.
"""
from collections import defaultdict
from geometry import (Q,Poly,d,one,K,N,raw,level,wp,area,mul,sub,add,b,t,
                      I,signs,cross,best18,star,D0)

h=Q(1,512)*d
L=10*N  # integer address = k*L+j for the real point k+j*h
def base(k):
    start=N if k!=2 else 1-2*N
    return (L*k+start,L*k+start+N)
def node(x):
    k=(x+L//2)//L
    return k,x-k*L
def ok(lo,hi):
    # All bulk intervals, even on projecting, are far from all anchors.
    k,j=node(lo)
    m,u=node(hi-1)
    return (k==m and k in I and lo<hi and
            ((N//2<=j<=u<=3*N and k!=2) or (-3*N<=j<=u<=-N//2 and k==2)))
def move(ab,r): return (ab[0]+r,ab[1]+r)
def avg(ab):
    assert ok(*ab)
    k,j=node(ab[0])
    return k+h*(j+Q(ab[1]-ab[0]-1,2))
def score(s,l):
    r=Q(l,256)-16
    p=[wp(i,r,s[i]) for i in I]
    v=area(*p)
    assert v==(1+d**2*Q(r,2))**2+d**2*sum(s[i]*s[i-1] for i in I)
    return v
def check_edges():
    # Values on the affine basis in (x,y,l) suffice. + and - orientations
    # have opposite actual edges. Equal projected pairs imply equal vectors.
    for i in I:
        j=(i+1)%3
        assert cross(t[i],t[j])==3
        for x,y,l in ((0,0,0),(1,0,0),(0,1,0),(0,0,1)):
            e=sub(wp(j,Q(l,256)-16,y),wp(i,Q(l,256)-16,x))
            reconstructed=add(mul(1-8*d**2,sub(b[j],b[i])),
                              sub(mul(d*(y+l*h),t[j]),mul(d*(x-l*h),t[i])))
            assert e==reconstructed
    assert 3*N*Q(D0,512)<Q(1,10)
    assert 10*D0+300*D0**2<Q(1,4) # distinct nominal edges including negatives

data=[(a*w,level(r),[base(k) for k in s]) for a,w,s,r in raw()]
def bump(events,p,q,v):
    events[p]+=v
    events[q]-=v

def axis(i):
    # Direct S_l convolution of integer interval indicators. Entries are
    # in units of 1/N (with 1/4096 common factor suppressed).
    oneB=defaultdict(int)
    zeroB=defaultdict(int)
    for w,l,xyz in data:
        ab=xyz[i]
        bump(zeroB,*move(ab,l),-w)
        for j in range(1-abs(l),abs(l),2):
            bump(oneB,*move(ab,j),(-w if l>0 else w))
    for pos,change in oneB.items():
        zeroB[pos+1]-=change
    return (zeroB,oneB)
def stats(events):
    # Signed sum, Jordan total variation and twice the unsigned first
    # moment, separately for k and j. Points in each run have constant mass.
    prev=v=net=tv=k2=j2=count=0
    for pos in sorted(events):
        if not events[pos]: continue
        if v:
            assert ok(prev,pos)
            k,j=node(prev)
            delta=v*(pos-prev)
            net+=delta
            tv+=abs(delta)
            k2+=2*k*abs(delta)
            j2+=(2*j+pos-prev-1)*abs(delta)
            count+=1
        v+=events[pos]
        prev=pos
    assert v==0 and net==0 and tv>0
    return count,Q(tv,N),(Q(k2,2*tv)+Q(j2,2*tv)*h)

def bulk(i):
    # Actual signed projection of the original smears, partitioned into
    # disjoint rectangles of constant density. Unit 1/N^2.
    rs=[(w,move(xyz[i],-l),move(xyz[(i+1)%3],l)) for w,l,xyz in data]
    xs=sorted({x for _,X,Y in rs for x in X})
    ys=sorted({y for _,X,Y in rs for y in Y})
    pieces=[]
    for a,c in zip(xs,xs[1:]):
        for b0,e in zip(ys,ys[1:]):
            v=sum(w for w,(x,z),(y,r) in rs if x<=a<z and y<=b0<r)
            if v:
                assert ok(a,c) and ok(b0,e)
                pieces.append((v,(a,c),(b0,e)))
    return pieces
def integrate(rects,index):
    # Project disjoint rectangles onto one axis, keeping integer unit 1/N^2.
    events=defaultdict(int)
    for v,*box in rects:
        p,q=box[1-index]
        bump(events,*box[index],v*(q-p))
    return events
def check():
    check_edges()
    rawmass=sum(abs(w) for w,l,xyz in data)
    rawscore=sum(abs(w)*score([avg(ab) for ab in xyz],l) for w,l,xyz in data)
    assert (rawscore-rawmass*(1-Q(21,1000)*d**2)).sign()>0
    bulkParts=[bulk(i) for i in I]
    Bmass=Rmass=0
    Bscore=Rscore=Poly()
    TV=[0,0,0]
    for i,rects in enumerate(bulkParts):
        for v,ab,cd in rects:
            weight=Q(abs(v)*(ab[1]-ab[0])*(cd[1]-cd[0]),N*N)
            TV[i]+=weight
            Rmass+=weight
            Rscore+=weight*score((avg(ab),avg(cd),one),0)
    assert min(TV)>0
    print('bulk rectangles on the three pairs',*[len(rs) for rs in bulkParts])
    print('control, omit pair repairs: variation >=',min(TV)/4096,'on EACH pair')
    for i in I:
        lines=axis(i)
        sizes=[]
        for l,events in enumerate(lines):
            size,mass,x=stats(events)
            sizes.append(size)
            Bmass+=mass
            Bscore+=mass*score((x,one,one),l)
            # Two images of this lift are line measures. The remaining
            # image vanishes separately since net==0 in stats.
            for sg in (-1,1):
                pair=i if sg==-1 else (i-1)%3
                TV[pair]+=mass
                Rmass+=mass
                Rscore+=mass*score((x+sg*l*h,one-sg*l*h,one),0)
        print('axis',i,'constant nonzero runs B0,B1',*sizes)
        for sg in (-1,1):
            pair=i if sg==-1 else (i-1)%3
            index=0 if sg==-1 else 1
            residual=integrate(bulkParts[pair],index)
            # Lines orthogonal to this axis have net zero individually.
            for l,events in enumerate(lines):
                for pos,change in events.items():
                    residual[pos+sg*l]+=N*change
            assert not any(residual.values())
            # Thus -R_pair, lifted on this pair at level 0, has
            # zero projection to either OTHER pair, and exactly
            # cancels each rectangle and line of its own pair.
            del residual
        del lines,events
    assert sum(TV)==Rmass
    assert 0<Bmass+Rmass<4096*Q(1,10**9)
    print('added mass B, R',Bmass/4096,Rmass/4096)
    print('pair residuals after inserting -R, all cross projections zero')
    # Mean area is multi-affine in the smeared coordinates at fixed height.
    total=rawmass+Bmass+Rmass
    mean=(rawscore+Bscore+Rscore)*Q(1,total)
    print('exact mean 2A/3 ascending coefficients',*map(str,mean))
    print('at d=10^-32, (mean 2A/3 - 1) / d^2 (exact)')
    print(sum(z*D0**j for j,z in enumerate(mean[2:])))
    assert (mean-(1-d**2*Q(21,1000))).sign()>0
    assert (one-mean).sign()>0
    for label,target in (('18',best18),('30',star)):
        assert (mean-target).sign()>0
        print('strict gap vs M on',label,'for full interval')
    print('control: no strict gain on limit hexagon')
if __name__=='__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    check()
