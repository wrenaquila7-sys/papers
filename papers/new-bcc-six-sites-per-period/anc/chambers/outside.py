"""Independently enumerate the maps starting from outside cycles."""
import subprocess,sys,math
from itertools import combinations
from pathlib import Path
R=Path(__file__).resolve().parent
assert __debug__
def cycles(a):
    n=len(a);seen=[False]*n
    for i in range(n):
        if seen[i]:continue
        v=[]
        while not seen[i]:v.append(i);seen[i]=True;i=a[i]
        yield v
# Enumerate the permutation of the exterior walks, including length-two
# coincidences. Start each cycle at the least as yet unused side.
def outside(n,r):
    p=[-1]*n
    def step(free,start,last,left):
        if last!=start and (not free or left>=2):
            p[last]=start
            if not free:
                if left==1:yield tuple(p)
            elif left>=2 and free.bit_count()>=2*left-2:
                lo=free&-free
                yield from step(free-lo,lo.bit_length()-1,lo.bit_length()-1,left-1)
        if free.bit_count()<=2*(left-1):return
        temp=free
        while temp:
            b=temp&-temp;temp-=b;j=b.bit_length()-1;p[last]=j
            yield from step(free-b,start,j,left)
    yield from step((1<<n)-2,0,0,r)
def action(n,k):
    for d in [1,-1]:
        for a in range(k):
            for b in range(max(1,n-k)):
                x=[(a+d*i)%k for i in range(k)]+[k+(b+d*i)%(n-k) for i in range(n-k)]
                yield x,d
                if 2*k==n:yield [(z+k)%n for z in x],d
def images(p,G):
    for h,d in G:
        q=[0]*len(p)
        if d==1:
            for j,x in enumerate(p):q[h[j]]=h[x]
        else:
            for j,x in enumerate(p):q[h[x]]=h[j]
        yield tuple(q)
def graph_solution(p,t,colors,k,wrap):
    # A repeated position is an arc between two exterior face cycles.
    # Recover every integral solution by leaf removal in a spanning forest.
    n=len(t)
    cycles_t=list(cycles(t))
    faces={v:i for i,c in enumerate(cycles_t) for v in c}
    rem=[0]*len(cycles_t)
    if wrap:
        rem[faces[k-1]]=1;rem[faces[n-1]]-=1
    data=[(i,faces[i],faces[p.index(i)]) for i in range(n) if colors.index(colors[i])!=i]
    F=list(range(len(rem)))
    forest=[];extra=[]
    for i,a,b in data[::-1]:
        if F[a]==F[b]:extra.append(i);continue
        forest.append((i,a,b))
        u,v=F[a],F[b]
        F=[u if x==v else x for x in F]
    assert len(extra)==2-wrap
    def solve(l):
        x=[0]*n
        supply=rem[:] if l is None else [0]*len(rem)
        if l is not None:
            x[l]=1;supply[faces[l]]-=1;supply[faces[p.index(l)]]+=1
        edges=forest.copy()
        while edges:
            verts=[v for _,a,b in edges for v in (a,b)]
            leaf=next(i for i in verts if verts.count(i)==1)
            e=next(row for row in edges if leaf in row[1:])
            i,a,b=e
            x[i]=supply[a] if leaf==a else -supply[b]
            supply[a]-=x[i];supply[b]+=x[i];edges.remove(e)
        assert not any(supply)
        return x
    return [solve(k) for k in (([None] if wrap else [])+extra)]
def test(n,inside,mode):
    v=6-inside
    disk=mode<0
    ks=[n] if disk else range(2,n//2+1)
    truth={}
    for k in ks:
        nxt=tuple(list(range(1,k))+[0]+([] if disk else list(range(k+1,n))+[k]))
        sym=list(action(n,k))
        seen=set()
        for t in outside(n,n-v-int(disk)):
            p=tuple(nxt[i] for i in t)
            if p in seen:continue
            C=list(cycles(p))
            if len(C)!=v:continue
            colors=[0]*n
            for c in C:
                for i in c:colors[i]=c[0]
            if any(colors[i]==colors[j] for i,j in enumerate(nxt)):continue
            if not disk and bool(set(colors[:k])&set(colors[k:]))!=bool(mode):continue
            orbit=list(images(p,sym));seen.update(orbit)
            X,Y=graph_solution(p,t,colors,k,int(mode==1))
            actual=len(set(zip(colors,X,Y)))+inside
            if mode!=1 and actual<8:continue
            truth[k,min(orbit)]=actual
    # Compare complete orbit sets. For each of the supplied coordinates
    # verify signed walk closure, rank and primitivity independently.
    args=['boundary.py',n,v] if disk else ['annular.py',n,inside,mode]
    output=subprocess.check_output([sys.executable,'-B',str(R/args[0]),*map(str,args[1:])],stderr=subprocess.DEVNULL,text=True)
    got=set()
    for row in output.splitlines():
        h=list(map(int,row.split()))
        k=n if disk else h.pop(0)
        c,x,y,p=(h[i*n:(i+1)*n] for i in range(4))
        key=k,min(images(p,action(n,k)))
        assert key in truth and key not in got
        got.add(key)
        prev=lambda i: (i-1)%k if i<k else k+(i-1-k)%(n-k)
        assert all(c[j]==c[p[j]] for j in range(n)) and len(set(c))==v
        b=[0]*n
        if mode==1:
            b[k-1]=1;b[-1]=-1
            assert y==[int(i>=k and c[i] in c[:k]) for i in range(n)]
            assert any(c[i]==c[j] and x[i]==x[j]==0 for i in range(k) for j in range(k,n))
        else:assert truth[key]==len(set(zip(c,x,y)))+inside
        for orbit in cycles([prev(u) for u in p]):
            for z,sgn in ((x,1),(y,0)):
                assert sum(z[i]-z[p[i]]-sgn*b[i] for i in orbit)==0
        assert max(map(abs,x+y))<=1
        assert all(x[c.index(a)]==y[c.index(a)]==0 for a in c)
        vec=list(zip(x,y))+([(1,0)] if mode==1 else [])
        assert math.gcd(*(a*d-b*c for (a,b),(c,d) in combinations(vec,2)))==1
    assert set(truth)==got
    print('boundary',n,'interior',inside,'kind',mode,'exact',len(got),flush=True)
    return len(got)
if __name__=='__main__':
    x=sum(test(n,i,mode) for mode in [0,1] for i in [0,1] for n in range(8-i-mode,10-3*i))
    y=sum(test(n,i,-1) for i in (2,1,0) for n in range(8-i,13-3*i))
    assert (x,y)==(119,2285)
    print('PASS every exterior identification',x,y)
