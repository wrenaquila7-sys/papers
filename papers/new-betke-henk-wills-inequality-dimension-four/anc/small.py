"""Remaining lists for gap two and the two smallest consecutive pairs."""
from prices import *
from itertools import combinations_with_replacement

def several(q,s,rows):
    Q=q**3
    H=q*q*((s-q)*s*s+1)
    rate=[];r=F(0)
    for i,(v,p) in enumerate(rows):
        r=max(r,F(i*q*q-p*(s*s-q*q),v))
        rate.append(r)
    result=defaultdict(list)
    def search(n,p,v,t,top):
        if p>Q or v>G:return
        h=q*q*n-(s*s-q*q)*p
        if t>=2 and h>=H:result[t].append((n,p,G-v))
        if t==6 or 6*(G-v)<G-4:return
        for i in range(top,-1,-1):
            if (G-v)*rate[i]<H-h:break
            a,b=rows[i]
            if v+a<=G:search(n+i,p+b,v+a,t+1,i)
    search(0,0,0,0,len(rows)-1)
    for t,L in result.items():
        print(q,s,t,'sections',len(L),'lists, max n',max(L)[0],'max w in billionths',max(w for n,p,w in L))
    if s==q+2:
        for t,L in result.items():
            assert q in (5,7) and t==2
            assert all(25*w<G for n,p,w in L)
            bonus=4*q-1-F(2*(2*q-1),q)
            margin=max(n+F(2*(Q-p),q)+2*bonus-(s**3-Q+1) for n,p,w in L)
            print('gap two margin',margin)
            assert margin<0
    elif q==4:
        assert all(n<=60 for L in result.values() for n,p,w in L)
    else:
        for t,L in result.items():
            assert all(n<=(83 if t==2 else 69) for n,p,w in L)
        w=max(w for n,p,w in result[2] if n>=82)
        print('n >= 82, w in billionths',w)
        assert 30*w<G
        assert any(30*w>G for n,p,w in result[2] if n>=79)
        assert [n for n in range(84) if bill(5,1,3)[125-n]>=92-n]==[82,83]
        f=bill(5,4,8)
        costs=[0]
        for j in range(1,93):costs.append(min(prices(5,4)[i]+costs[max(0,j-i)] for i in range(1,9)))
        def cost(t):return costs[t]
        low=min(((13*n+10)//11+cost(92-n),n) for n in range(84))
        assert low==(126,83)
        weak=[n for n in range(84) if (20*n+16)//17+cost(92-n)<=125]
        print('final bound',low,'weaker ratio 17/20 leaves',weak)
        assert weak==[83]

def parity(relax=False):
    a=(0,1,4,6,9,14,18,21,24)
    r=[0]*29
    for z in combinations_with_replacement(range(9),8):
        n=sum(z)
        if n>28:continue
        if not relax and z[-1]>=5 and z[0]==0:continue
        r[n]=max(r[n],sum(a[i] for i in z))
    return r

def one(b,q):
    s=q+1;M=s**3-q**3
    r=parity();weak=parity(True);control=[]
    for k in range(1,q):
        J=min(3*k,2*q-1)
        f=bill(q,k,J)
        first=s+(s+1)*k
        last=M if k==q-1 else first+s
        def cap(d):return q**3-next((u for u,a in enumerate(f) if a>=d+1),q**3)
        print('one',q,k,'prices',prices(q,k)[1:J+1],'initial cap',cap(first))
        for D in range(first,last+1):
            p=cap(D)
            if q==4:
                assert p<=28
                for j in range(1,p+1):
                    assert r[j]<M+j-D
                    if weak[j]>=M+j-D:control.append((k,D,j))
                continue
            v,l=b[q,s,q+2][M-D]
            if p<l:continue
            assert 13<=D<=32 and l>=35 and M-D-p>=10
            if k==1:assert 5*v>4*G
            if k==3:assert p<=48 and M-D-p>=16
            if l+5*(D+1)<=125:assert D<=17 and 100*v>82*G
        # A covering plane at height zero. Try either orientation.
        def profile(t):
            for i in range(1,q):
                u=max([1]+[(q*(d-j)//d)**2 for d,z in [(t,-1),(q+2-t,1)]
                             for j in range(1,d+1) if z*j%q==i])
                money=q*q-u
                if q==5 and k==1:yield 3
                elif q==5 and k==2:
                    yield max([money//5]+[j for j in range(1,J+1) if prices(q,k)[j]<=money])
                else:yield f[money]
        out=max(sum(profile(t)) for t in range(q+3))
        print('covering plane, outside increase at most',out)
        assert out<=first
    if q==4:
        print('dropping the parity condition leaves',control)
        assert control and r[28]==76

if __name__=='__main__':
    b=load()
    for q in (5,7,8,9,10,11,12,13):several(q,q+2,b[q,q+2,q])
    for q in (4,5):
        one(b,q)
        several(q,q+1,b[q,q+1,q])
