"""Exact final interval from tau=2*sqrt(3)-3 to .465, including the tie."""
from interval4 import *
from wall4fit import wallcells
from math import isqrt
a=F(4641,10000)
b=F(93,200)
def price(t):
    rec=json.loads(Path('poly4/wall.json').read_text())
    d=rec['d']
    C=coeff(b)
    assert len(C)==len(rec['price'])==len(mm(d))
    ratio=(t*t+6*t-3)/(b*b+6*b-3)
    return d,[F(x)+t*F(y)+ratio*(z-F(x)-b*F(y)) for (x,y),z in zip(rec['price'],C)]
def mult(x,y):
    r,s=x;u,v=y
    return r*u+3*s*v,r*v+s*u
def weights(n):
    # t0-a=(20000 sqrt3-34641)/10000, b-t0=(34650-20000 sqrt3)/10000
    x=(-34641,20000);y=(34650,-20000)
    Z=[]
    for i in range(n+1):
        z=(comb(n,i),0)
        for _ in range(i):z=mult(z,x)
        for _ in range(n-i):z=mult(z,y)
        Z.append(z)
    assert sum(p for p,q in Z)==9**n and sum(q for p,q in Z)==0
    assert 34641**2<3*20000**2<34650**2
    return np.array(Z,dtype=object).T
def endpoint(V):
    # Final component is the homogeneous denominator H^d times a positive factor.
    x,y=V[0,-1],V[1,-1]
    assert x+y*sy.sqrt(3)>0
    e=x*x-3*y*y
    assert e!=0
    M=1<<130
    lo=[];hi=[]
    for p,q in zip(*V[:,:-1]):
        u,v=mult((p,q),(x,-y))
        if e<0:u=-u;v=-v
        u*=M;v*=M
        if v:
            floor=isqrt(3*v*v)
            if v<0:floor=-1-floor
            z=(u+floor)//abs(e)
            lo.append(z);hi.append(z+1)
        else:
            lo.append(u//abs(e));hi.append(-((-u)//abs(e)))
    return M,lo,hi
def run():
    d,_=price(b)
    n=2*d+2
    T,L=interp(n)
    W=weights(n)
    Z=[]
    start=perf_counter()
    for j in range(n+1):
        t=a+(b-a)*F(j+1,n+2)
        _,c=price(t)
        S=list(wallcells(t))
        assert len(S)==160
        D,U,Q=normalize(*body(t))
        R=D[::2]
        Z.append((S,prepare(d,c),(9-t*t)**d,set(images(U,Q)),set(images(R,tuple(map(neg,R))))))
    vi=[data(d)[1][tuple(d*int(i==j) for i in range(5))] for j in range(5)]
    N=J=R=0
    print('start wall',d,n,flush=True)
    for i in range(160):
        bs=[];ds=[]
        for S,op,H,_,_ in Z:
            x,e=exact(S[i],d,op)
            bs.append(x+[e]);ds.append(H/e)
        h=lcm(*(z.denominator for z in ds))
        scale=np.array([int(z*h) for z in ds],dtype=object)
        V=(T*scale)@np.array(bs,dtype=object)
        ring=W@V
        M,lo,hi=endpoint(ring)
        for j,idx in enumerate(vi):
            old=all(S[i][j] in P for S,op,H,P,U in Z)
            new=all(S[i][j] in U for S,op,H,P,U in Z)
            if old or new:
                assert lo[idx]==hi[idx] and abs(lo[idx])==M
            else:assert max(abs(lo[idx]),abs(hi[idx]))<M
            if not old:assert abs(int(V[n,idx]))<int(V[n,-1])
        for k in range(n+2):
            if k==0:p,z=lo,M
            elif k==n+1:p,z=hi,M
            else:
                p=V[k].tolist()
                z=p.pop()
            assert z>0
            try:nodes,depth,hits=exact_tree(p,z,d)
            except Exception:
                print('reject',i,k,flush=True);raise
            N+=nodes;J+=hits;R=max(R,depth)
        if i%20==19:print(i+1,N,R,J,round(perf_counter()-start,1),flush=True)
    print('PASS',160*(n+2),N,R,J,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run()
