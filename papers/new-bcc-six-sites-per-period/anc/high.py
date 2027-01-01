from itertools import combinations,combinations_with_replacement
from collections import Counter
if not __debug__:raise SystemExit("Enable assertions")
V=set(range(6))
E=list(combinations(range(6),2))
pairs=lambda x:list(combinations(sorted(x),2))
parts=[({0,i,j},V-{0,i,j}) for i,j in combinations(range(1,6),2)]
inside=[pairs(A)+pairs(B) for A,B in parts]
touch=[[i for i in range(10) if e in inside[i]] for e in E]
cross=[i for i in range(10) if (0,1) not in inside[i]]
def rules(a,b):
    A,B=parts[a]
    C,D=parts[b]
    if len(A&C)==1:C,D=D,C
    X=A&C
    Y=B&D
    u,=A-X
    v,=B-Y
    assert len(X)==len(Y)==2
    return [(min(x,y),max(x,y)) for x in X for y in Y],pairs(X)+pairs(Y)
options=[]
for k in range(4):
 for both in combinations(cross,k):
    zeros=set()
    large=set()
    for i,j in combinations(both,2):
        a,b=rules(i,j)
        zeros.update(a)
        large.update(b)
    if not zeros&large:options.append((both,zeros,large))
def size(d):
    m={e:4 for e in E}
    for e in d:m[e]-=1
    return m
def visit(m,T,counts):
    n=[sum(m[e] for e in E if i in e) for i in range(6)]
    lo=[];hi=[];extra=[]
    for s in inside:
        L=0;H=7;K=3
        for tri in s[:3],s[3:]:
            x,y,z=sorted(m[e] for e in tri)
            t=x+y+z-5
            K=min(K,t-4 if x>=3 else -1)
            L=max(L,t-min(x*y,6),3 if x==4 else 0)
            if (0,1) in tri:L=max(L,t-5)
            H=min(H,t)
        lo.append(L);hi.append(H);extra.append(K)
    r=[T-12-n[i]-n[j]+2*m[i,j] for i,j in E]
    f=[n[i]+n[j]-20-m[i,j] for i,j in E]
    for both,zeros,large in options:
        if T<51 and both:continue
        low=lo.copy();high=hi.copy()
        for j in both:low[j]=-2;high[j]=extra[j]-2
        if sum(low)>T-38 or any(a>b for a,b in zip(low,high)):continue
        counts[len(both),'sum']+=1
        # Each zero requires R_ij=0. Each large entry requires R_ij at least 6.
        def test(i,total):
            if total>T-38 or total+sum(high[i:])-sum(low[i:])<T-38:return
            for h,e in enumerate(E):
                a=sum(low[j] for j in touch[h])
                if a>min(f[h],r[h]-(6 if e in large else 0)):return
                if e in zeros and sum(high[j] for j in touch[h])<r[h]:return
            if i==10:
                counts[len(both),'full']+=1
                torus=set().union(*(inside[j] for j in both))
                flat=set(torus)
                groups=[]
                for j,s in enumerate(inside):
                    if j in both:continue
                    for tri in s[:3],s[3:]:
                        e0,e1,e2=sorted(tri,key=m.get)
                        if (m[e0],m[e1],m[e2])==(3,4,4) and low[j]<=1:
                            groups.append({e1,e2})
                            if low[j]==0:flat.update({e1,e2})
                if len(torus):groups.append(torus)
                while True:
                    a=len(flat)
                    for g in groups:
                        if g&flat:flat.update(g)
                    if len(flat)==a:break
                if (0,1) in flat:return
                raise AssertionError((m,both,low))
            a,b=low[i],high[i]
            for t in range(a,min(b,a+T-38-total)+1):
                low[i]=high[i]=t
                test(i+1,total+t-a)
            low[i],high[i]=a,b
        test(0,sum(low))
for T in range(54,49,-1):
 counts=Counter()
 for d in combinations_with_replacement(E[1:],54-T):
    visit(size(d),T,counts)
 print(T,'before and after incidences',[(counts[k,'sum'],counts[k,'full']) for k in range(4)],flush=True)
print('PASS')
