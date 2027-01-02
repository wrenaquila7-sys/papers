from r3geom import *
def body(t):
    P=canonical([(1,0),(0,1),(-1,-1)])
    Q=tuple(map(neg,P))
    L=[]
    for i,j in [(0,1),(2,-1),(1,1),(0,-1),(2,1),(1,-1)]:
        u=mul(j,P[i])
        v=add(sub(P[i-1],P[i-2]),mul(t,u))
        L.append((u,v))
    C=tuple(add(a,mul(det(sub(b,a),w)/det(v,w),v)) for (a,v),(b,w) in zip(L,L[1:]+L[:1]))
    check(C,P,Q)
    return C,P,Q
