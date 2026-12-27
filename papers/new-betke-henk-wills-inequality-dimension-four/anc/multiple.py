"""Ordered-list score test for two to six spanning sections."""
from prices import *

@cache
def bonus(q,z,h,w):
    # No charges give zero. For nonempty lists fix the smallest endpoint
    # price from area on either end, by considering a designated first end.
    # Costs of the opposite end may be smaller; reversal already covers this.
    J=9 if q==6 else 2*q-2
    e=[q*j-prices(q,q-1)[j] for j in range(J+1)]
    top=0
    for i in range(1,J+1):
        a={i:e[i]*R}
        for t in range(1,int(2*q*w)+2):
            if F(t-1,3)+F(h,6)>q*w:break
            fee=z*max(0,h+1-t)*fmin(q,i)/3
            top=max(top,F(max(a.values()),R)-fee)
            a={j:e[j]*R+max(x-z*pairs[q,q-1,p,j] for p,x in a.items()) for j in range(1,J+1)}
    return top
def run(q,grid,control=False):
    Q=q**3;s=q+1;M=s**3-Q;H=q*q*(s*s+1);GG=q*(s*(s+q)+1)
    rows=grid[q,s,q];J=9 if q==6 and not control else 2*q-2
    if q<=11:assert all(2*3*q*pairs[q,q-1,i,j]>=(i+j)*R for i,j in product(range(1,J+1),repeat=2))
    assert q*(1+F(3,q))**3*F(7,48)<=3*q*F(7,48)+F(J,q)
    assert F(3*q,2)+6+3*(q-2-F(q,2))<=3*q
    ratio=[];u=0
    for i,(v,p) in enumerate(rows):
        u=max(u,F(q*q*i-(2*q+1)*p,v))
        ratio.append(u)
    out=defaultdict(list)
    def assess(idx,n,p,w):
        out['all'].append((idx,n,p,w))
        # H already forces the cost bound and rules out three or more at high W.
        assert w<F(6,25) and q<=11
        if len(idx)>=3:assert w<F(1,12)
        # Up to two active nonspanning, actual W below 7/48.
        if w<F(7,144) and q==6:
            extra=0
        else:extra=int(3*q*q*w)
        out['I'].append(n+2*J+extra-M-1)
        def gamma(lam,amount):return q*n-p+int(lam*q*w+amount)-GG
        if w<F(1,12):return
        # More than two active, W below 7/48. Handle immediate neighbour of width >=1/2.
        z={6:40,7:60,8:80,9:100}[q]
        p0=bonus(q,z,0,F(7,48))
        p1=bonus(q,z,F(q,2),F(7,48))
        out['middle'].append(gamma(z,p0+p1))
        if w<F(7,48):return
        # Wide payers need no additive term. Narrow ones are exterior.
        z={6:50,7:60,8:80}[q]
        high=F(6,25)
        assert bonus(q,z,q,high)==0
        p0=bonus(q,z,0,high)
        p1=bonus(q,z,F(q,2),high)
        out['far'].append(gamma(z,2*p0+p1))
        if w>=F(1,6):
            # First two intermediate sections have widths >=2/3, >=1/3
            p1=bonus(q,z,F(2*q,3),high)
            p2=bonus(q,z,F(q,3),high)
            out['third'].append(gamma(z,2*p0+p1+p2))
    def cases(n,p,v,idx):
        h=n*q*q-(2*q+1)*p
        if p>Q or v>G:return
        w=F(G-v,G)
        if len(idx)>=2 and h>=H:assess(idx,n,p,w)
        if w<F(1,6):return
        top=idx[-1] if idx else M
        for i in range(top,-1,-1):
            if (G-v)*ratio[i]<H-h:break
            a,c=rows[i]
            if v+a<=G:cases(n+i,p+c,v+a,idx+(i,))
    cases(0,0,0,())
    key=out.pop('all',[])
    print('many',q,'control' if control else 'base',len(key),'max n',max([x[1] for x in key],default=0),
          'max w',max([x[-1] for x in key],default=0),{k:max(a) for k,a in out.items()})
    return all(max(arr)<0 for arr in out.values())
if __name__=='__main__':
    b=load()
    for q in range(6,22):assert run(q,b)
    assert not run(6,b,True)
