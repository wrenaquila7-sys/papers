"""Exact affine and angular bounds for shortest edges of arbitrary components."""
from fan import *
def trial(L=Q('1.307'),a=Q('.723'),goal=Q('1.463504'),M=96,verbose=False):
    d0=Q('1.2')
    assert d0<L<Q('1.32') and Q(2,3)<a<Q(8,9)
    assert f(goal)>db and L*L<4*a
    X=W(a)
    U=Q(int(float(X)*10**12)+3,10**12)
    assert X<f(U)
    cap=b*f(a)**2*f(a).sqrt()
    def E(d):return cap*D(f(d)/(2*f(a).sqrt()))
    due=F(2)*cap/5-b*X/f(goal)
    print('check',L,a,goal,'W',X.str(14),'upper',U,'per site',due.str(14))
    print('cheap', (E(d0)-due).str(12), 'large',(11*E(L)/6-due).str(12),'pair', (2*(due-E(L))).str(12),flush=True)
    if not (E(d0)>due and 11*E(L)/6>due):return False
    def tilted(x):
        line=' '.join(str(round(float(z)*10**6)) for z in (L*L,L*L,4-L*L,a,x))
        raw=subprocess.check_output([str(R/'tilted')],text=True,input=f'{M} {line}\n')
        p,r,g,t,u,n=map(int,raw.split())
        assert n==160*M**5 and 0<=t<n and u<=0 and 2*(p+r)>g>0
        if verbose:print('cross plane',line,'terms',p,r,g,t,u,n)
        return Q(p+r,2*n),Q(g,n),Q(t,n),Q(u,n)
    singles=[]
    for mill in [1820,2040,2200,2350,2500,2650]:
        vals,line=plane(L,a,Q(mill,1000),False,M)
        if verbose:print('single plane',line,'terms',*vals)
        singles.append(vals)
    levels=[Q(v,1000) for v in (0,250,500)]
    planes=[tilted(v) for v in levels]
    assert planes[0][3]==0
    def major1(d):
        out=[]
        for p in singles:
            q,r,g,t=p
            # Bound B and the radius relation by different fractions of the same support.
            for j in (0,4,6,7,8,9,10):
                u=g*j/10
                assert q>g/4 and r>g/4 and g>0
                v=u/(4*r-g) if j else 1
                z=t*a+max(q-g/4-u*v/4,0)*d*d+max(r-g/4-u/(4*v),0)*4
                out.append((z+u*(2+v+1/v),g-u))
        return out
    def verify(l,d,k):
        need=2*(due-E(d))
        if need<0:return True
        # required lower bound for (a-W-U)*sigma
        raw=need*(3*k)/(pi*f(l))
        y=Q(int(float(raw)*10**12)+3,10**12)
        assert f(y)>raw>0
        sh=root_lo(1-l*l/4)+Q(1,10**8)
        assert sh*sh>=1-l*l/4 and sh>0
        m=l*l/(4*sh);h=1+sh
        def basic(P):
            u=max(2*m,(P-d*d/2)/sh,root_lo(max(0,8*(P-2))))
            return max(m*m,m*(u-m),h*(u-h))
        lines=major1(d) if k==1 else []
        S=(d*d+L*L)/4;star=4-S
        assert L*L/(4-L*L)<Q(4,5)
        counts=[0,0,0,0]
        def interval(P,Q1):
            counts[0]+=1
            sigma=basic(P)
            if k==1:
                r=min(u+v*Q1 for u,v in lines)
                if sigma*(a-U-r)>y:return True
            else:
                def cost(w,j=0):
                    # P=mean cross squared length, w=S-(A+B)/4, chord dot X.
                    x=levels[j]
                    return min(4*p*(S-w)+g*(Q1-S+w)+t*a+c*x for p,g,t,c in planes)
                w=max(0,P-star)
                if sigma*(a-U-cost(w))>y:return True
                wcap=w+Q(20,1000)
                if sigma*(a-U-cost(wcap))>y and P>=3:
                    counts[1]+=1
                    def contact(i,j):
                        counts[2]+=1
                        zz=star-P+j
                        assert zz>=0
                        z=max(sigma,2*(P-2)-Q(4,5)*zz)
                        if z*(a-U-cost(i))>y:return True
                        # Distinguish small and large chord dot products.
                        L2=d*d-4*j
                        if L2>levels[2] and z*(a-U-cost(i,2))>y:
                            ok=True
                            for q in (0,1):
                                c=levels[q+1]/L2
                                D2=max(0,L2*((1-c*c)*(P-S)-2*(1+c)*zz))
                                G=z*(1+Q(3,10)*min(Q(1,4),D2/(4*z*z)))
                                ok=ok and G*(a-U-cost(i,q))>y
                            if ok:return True
                        if j-i<=Q(1,2000):return False
                        r=(i+j)/2
                        return contact(i,r) and contact(r,j)
                    if contact(w,wcap):return True
            if Q1-P<=Q(1,50000):
                print('failed',k,'length',float(l),float(d),'P',float(P),float(Q1),'sigma',float(sigma),'need',float(y),'got',float(sigma*(a-U-(r if k==1 else cost(w)))),flush=True)
                return False
            counts[3]+=1
            mid=(P+Q1)/2
            return interval(P,mid) and interval(mid,Q1)
        ok=interval(l*l,Q(4))
        if verbose:print('intervals',l,d,k,*counts,'test',y,'ok',ok,flush=True)
        return ok
    grid=[d0]+[Q(z,1000) for z in (1260,1290,1300,1305) if Q(z,1000)<L]+[L]
    outcome=True
    for l,d in zip(grid,grid[1:]):
        for k in (1,2):
            if not verify(l,d,k):outcome=False
    return outcome
if __name__=='__main__':
    if len(sys.argv)>1:
        for a in sys.argv[1:]:print(a,'passes',trial(*map(Q,a.split(',')),verbose=False),flush=True)
    else:assert trial(verbose=True)
