"""Integer model of mark counts over an allowed planar projection."""
from itertools import combinations
from math import gcd
from exact import Exact

def rows(C):
    # Maximal primitive rows with at least three sites.
    A=set(C)
    for x,y in combinations(sorted(C),2):
        a,b=y[0]-x[0],y[1]-x[1]
        h=gcd(a,b)
        if h<2:continue
        u,v=a//h,b//h
        if (x[0]-u,x[1]-v) in A or (y[0]+u,y[1]+v) in A:continue
        X=[(x[0]+i*u,x[1]+i*v) for i in range(h+1)]
        assert all(p in A for p in X)
        yield X

def group(C,q):
    D={}
    for x in sorted(C):D.setdefault(tuple(k%q for k in x),[]).append(x)
    return D

def model(q,C,core,real,lo,hi,num,den,extras=True):
    s=q+1; C=sorted(C)
    M=Exact();add=M.add
    base=group(core,q)
    G=group(C,q)
    assert set(core)<=set(real)<=set(C)
    B={x:b for b,X in G.items() for x in X}
    # p, f, y, a use the order and meaning in Section 13.
    p={b:M.var(int(b in base),q,-num,3) for b in G}
    f={b:M.var(0,1,0,5) for b in G}
    y={x:M.var(0,s,den,1) for x in C}
    a={x:M.var(int(x in real),1,0,0.8) for x in C}
    add([(v,-1) for v in p.values()],-lo)
    add([(v,1) for v in p.values()],hi)
    for b,U in G.items():
        add([(f[b],q),(p[b],-1)],0)
        add([(p[b],1),(f[b],-1)],q-1)
        add([(y[x],-1) for x in U]+[(p[b],1)],0)
        for x in U:add([(y[x],1),(a[x],-s)],0)
        for mask in range(1,1<<len(U)):
            V=[x for i,x in enumerate(U) if mask>>i&1]
            add([(y[x],1) for x in V]+[(p[b],-len(V)),(f[b],-1)],0)
    for U in group(C,s).values():
        add([(y[x],1) for x in U],s)
    for X in rows(C):
        h=len(X)-1
        # Interpolation with the inactive-endpoint allowances.
        for i,k,j in combinations(range(h+1),3) if extras else ():
            u,v,d=j-k,k-i,j-i
            e=max(0,s*v-2*d+1);g=max(0,s*u-2*d+1)
            add([(y[X[i]],u),(y[X[j]],v),(a[X[i]],e),(a[X[j]],g),(p[B[X[k]]],-d)],2*d-1+e+g)
        if h<q:continue
        # The extra test for two endpoints over the same residue.
        for i in range(h+1) if extras else ():
            for j in range(i+q,h+1,q):
                b=B[X[i]]
                for k in range(i+(j-i)//q,j,(j-i)//q):
                    add([(y[X[i]],1),(y[X[j]],1),(p[b],-1),(f[b],-2),(p[B[X[k]]],-1)],0)
        D=sorted(set(B[x] for x in X))
        # Only the triangle systems at five permit a full vertical plane.
        add([(p[b],1) for b in D],q*q-int(q==4 or num!=2))
        D2={b for b in D if sum(B[x]==b for x in X)>1}
        # Clear the denominator of the planar count bound.
        for F in (D,D2):
            add([(y[x],q*q) for x in X if B[x] in F]+
                [(p[b],-(s*s if b in F else s*s-q*q)) for b in D],0)
    return M
