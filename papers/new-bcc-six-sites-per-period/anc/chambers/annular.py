
from boundary import choices,cycles,Counter,Fraction,sys

def words(n,v,k):
    def add(a,t):
        i=len(a)
        if i==n:
            if t==v:yield a
            return
        for z in range(t if i+v-t==n else 0,min(t+1,v)):
            if i not in (0,k) and z==a[-1]:continue
            if i==k-1 and z==a[0] or i==n-1 and z==a[k]:continue
            yield from add(a+[z],max(t,z+1))
    yield from add([],0)
def sym(p,k):
    n=len(p)
    for swap in range(1+int(n==2*k)):
        for r in range(k):
            for t in range(n-k):
                for d in [-1,1]:
                    h=[(d*i+r)%k if i<k else k+(d*(i-k)+t)%(n-k) for i in range(n)]
                    h=[(u+k*swap)%n for u in h]
                    q=[0]*n
                    for i,j in enumerate(p):
                        if d==1:q[h[i]]=h[j]
                        else:q[h[j]]=h[i]
                    yield tuple(q)

def solve(a,p,c,b,k,wrap):
    rep=[i for i in range(len(a)) if i!=a.index(a[i])]
    A=[[Fraction(int(i in h)-int(p.index(i) in h)) for i in rep]+
       [Fraction(sum(b[i] for i in h))] for h in c]
    piv=[]
    for j in range(len(rep)):
        r=len(piv)
        v=next((i for i in range(r,len(c)) if A[i][j]),None)
        if v is None:continue
        A[r],A[v]=A[v],A[r]
        A[r]=[x/A[r][j] for x in A[r]]
        for i in range(len(c)):
            if i!=r:A[i]=[x-y*A[i][j] for x,y in zip(A[i],A[r])]
        piv.append(j)
    assert all(not row[-1] for row in A[len(piv):])
    free=[i for i in range(len(rep)) if i not in piv]
    assert len(free)==2-wrap
    result=[]
    for j in ([-1]+free if wrap else free):
        v=[0]*len(p)
        if j>=0:v[rep[j]]=1
        for u,h in enumerate(piv):
            assert A[u][j].denominator==1
            v[rep[h]]=(-1 if j>=0 else 1)*int(A[u][j])
        result.append(v)
    x,y=result
    if wrap:
       for i in range(len(p)):
           assert y[i]==int(i>=k and a[i] in a[:k])
    return x,y
def main(n,I,wrap):
    v=6-I
    cnt=Counter()
    for k in range(2,n//2+1):
        k0=lambda u: (u-1)%k if u<k else k+(u-k-1)%(n-k)
        b=[0]*n;b[k-1]=wrap;b[-1]=-wrap
        seen=set()
        for a in words(n,v,k):
            if bool(set(a[:k])&set(a[k:]))!=bool(wrap):continue
            for p in choices(a,v):
                if p in seen:continue
                seen.update(sym(p,k))
                c=list(cycles([k0(u) for u in p]))
                if len(c)!=n-v:continue
                assert min(map(len,c))>=2
                x,y=solve(a,p,c,b,k,wrap)
                if not wrap and len(set(zip(a,x,y)))+I<8:continue
                cnt[k,tuple(sorted(map(len,c)))]+=1
                print(k,*a,*x,*y,*p)
    print(n,I,wrap,sum(cnt.values()),sorted(cnt.items()),file=sys.stderr)
if __name__=='__main__':main(*map(int,sys.argv[1:]))

