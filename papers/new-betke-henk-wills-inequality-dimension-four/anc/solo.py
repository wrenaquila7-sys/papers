"""Single spanning tests with the uniform profile, exploiting the width q+2."""
from prices import *
from math import floor
from collections import Counter
def sizes(q,D):
    k=min(q-1,(D-q-1)//(q+2))
    return k,min(3*k,2*q-1,q+1+k,{6:9,7:12}.get(q,100))
def allowed(q,D,k,i,j):
    if q>9 or D>=(q+1)**2 or min(i,j)<=2*k:return True
    a=i-min(2*k,q+1)
    b=j-min(2*k,q+1)
    return a+b+(q+1)*(max(a,b)+1+(a==b))<=D
@cache
def strips(q,k,J,D,maxT):
    # All sequences up to maxT. Endpoints, length, actual charge sum, savings.
    # Test adjacent pairs and repeated nines at six. Keep both objective maxima.
    p=prices(q,k)
    states={(j,j,j==9 and q==6):[(j,q*j-p[j],0)] for j in range(1,J+1)}
    out=[]
    for t in range(1,maxT+1):
        step=defaultdict(list)
        for (i,j,hadnine),rows in states.items():
            for n,g,c in rows:
                if i<=j:out.append((t,i,j,n,g,c))
                if t==maxT:continue
                for h in range(1,J+1):
                    if not allowed(q,D,k,j,h):continue
                    if hadnine and q==6 and h==9 and not allowed(q,D,k,9,9):continue
                    step[i,h,hadnine or (q==6 and h==9)].append((n+h,g+q*h-p[h],c+pairs[q,k,j,h]))
        states={}
        for ends,L in step.items():
            # We use maxima of n and g separately, so preserve both.
            bestn=bestg=-1;keep=[]
            for n,g,c in sorted(L,key=lambda x:(x[2],-x[0],-x[1])):
                if n<=bestn and g<=bestg:continue
                bestn=max(n,bestn);bestg=max(g,bestg)
                keep.append((n,g,c))
            states[ends]=keep
    return out
def simple(q,k,J,u,D):
    # u bounds q*W. The two smallest cases at six use C=16.
    C=16 if q==6 and D<17 else (3 if q<=14 else 4)*q
    assert C>=max(2*q,F(3*q,2)+6+3*max(0,k-1-F(q,2)))
    if u<q*F(1,6) and 2*J+C*u<D+1:
        if q<=14:assert all((i+j)*R<=2*C*pairs[q,k,i,j] for i,j in product(range(1,J+1),repeat=2))
        if (q*(1+F(3,q))**3-C)*u>J:return False
        return True
    return False
@cache
def side(q,k,j):
    # Exterior single-type positive increases. Use actual last increment.
    L=F(9,4)
    cost={0:0}
    f=fmin(q,j)
    for r in range(1,8):
        for m in range(1,k+1):
            for n in range(r-1+m,(r-1)*k+m+1):
                bound=max(r*(F(1,6)+f/4+F(m-1,3*q)),(f+F(2*(n-r)-(m-1),q))/3)
                if bound<=L:cost[n]=min(cost.get(n,3*R),floor(R*bound))
    return cost
@cache
def extras(q,k,i,j):
    D={}
    for x,a in side(q,k,i).items():
        for y,b in side(q,k,j).items():
            for t in range(5):
                cost=a+b+t*R//2
                if 4*cost<=9*R:
                    n=x+y+t*k
                    D[n]=min(D.get(n,3*R),cost)
    return D
def best_under(L):
    # Invert costs. Return only points of increasing value.
    hi=-1;out=[]
    for n,v in sorted(L.items(),key=lambda x:(x[1],-x[0])):
        if n>hi:
            hi=n;out.append((n,v))
    return out
def narrow(q,k,J,u,D,T):
    a=max(2,k if k<q-1 else q)
    c=F(3*q,2)+6
    assert c>=2*q
    cost={i:floor(R*max(0,i-a)/c) for i in range(floor(c*u+a)+1)}
    for t,i,j,n,g,v in T:
        if v>R*u:continue
        for b,z in extras(q,k,i,j).items():
            if z+v<=R*u:cost[b+n]=min(cost.get(b+n,3*R),z+v)
    A=best_under(cost)
    return max(i+j for i,x in A for j,y in A if x+y<=R*u)
def saving(q,k,J,u,D,T,m,relax=False):
    # Exact integer-combination test. A state is savings and minimum volume.
    def tab(width=0,mid=0,half=False):
        vals={0:floor(mid*R)}
        for t,i,j,n,g,c in T:
            end=min(fmin(q,i),fmin(q,j))/3
            if half:end+=F(1,24)
            z=max(floor(mid*R),c+floor(R*end*max(0,width+1-t)))
            if z<=R*u:vals[g]=min(vals.get(g,3*R),z)
        return best_under(vals)
    need=q*(D+1)-m
    A=tab()
    def peak(L,sub=0):
        return max([x+y for x,a in A for y,b in L if a+b<=R*(u-sub)],default=-1)
    if peak(A)<need and u<q*F(1,5):return 'price'
    if peak(A)>=need:
        if peak(tab(q,mid=F(q,12)))>=need:return 'wide?'
        if narrow(q,k,J,u,D,T)>=D+1:return 'near?'
    w=u/q
    V=1-w
    if w<F(1,5):return 'direct'
    assert w<F(1,3)
    # Further chord at distance two. Full width or use T=q+2 and the half segment.
    p=prices(q,k)
    a=[q*j-p[j] for j in range(J+1)]
    assert sorted(a)==a
    def mid(j):
        b=min(F(1,2),F((j-1)//3,q))
        return V/4+((1+b*(1+(0 if relax else V)))/16 if j else 0)
    for j in range(J+1):
        if w<mid(j):continue
        tmax=1+floor(2*q*(w-mid(j))) if j else 1
        for t in range(1,tmax+1):
            if peak(tab(q,mid=q*mid(j)),F(t-1,2))+t*a[j]>=need:return 'wide mid?'
            if peak(tab(F(q+2,2),mid=q*mid(j),half=True),F(t-1,2))+t*a[j]>=need:return 'narrow mid?'
    if w>=11*V/27:
        assert w<11*V/27+F(2,27)
        maxj=max(j for j in range(J+1) if mid(j)+V/9<=w)
        tmax=1+floor(2*q*(w-8*V/27))
        if peak(tab(F(2*(q+2),3),mid=q*8*V/27),q*V/9)+tmax*a[maxj]>=need:return 'far?'
    return 'combo'
def check(q,b,relax=False):
    Q=q**3;s=q+1;M=s**3-Q
    stats=Counter();left=[];mx=0
    for D in range(2*s+1,M+1):
        i=M-D
        v,p=b[q,q+1,q+2][i]
        if q*q*i-(2*q+1)*p<q*q*(s*s+1):stats['H']+=1;continue
        k,J=sizes(q,D)
        if bill(q,k,J)[Q-p]<=D:stats['classes']+=1;continue
        w=1-F(v,G);mx=max(mx,w)
        u=q*w
        if simple(q,k,J,u,D):stats['simple']+=1;continue
        assert q<=10 and u<F(9,4) and w<F(1,3)
        if u*5<q:
            e=[q*j-prices(q,k)[j] for j in range(J+1)]
            z=max(F(R*(e[i]+e[j]),2*pairs[q,k,i,j]) for i,j in product(range(1,J+1),repeat=2))
            if 2*max(e)+z*u<q*(D+1)-(Q-p):
                stats['area']+=1;continue
        T=strips(q,k,J,D,1+int(2*u))
        ans=saving(q,k,J,u,D,T,Q-p,relax)
        if '?' in ans:left.append((D,ans))
        stats[ans]+=1
    if relax:assert left==[(40,'narrow mid?')]
    print('control' if relax else 'solo',q,stats,'max w',mx,'left',left,flush=True)
    return not left
if __name__=='__main__':
    b=load()
    for q in range(6,18):assert check(q,b)

    assert not check(6,b,True)
