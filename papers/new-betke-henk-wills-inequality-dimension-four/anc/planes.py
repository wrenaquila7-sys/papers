"""Small plane-intersection table. Integer-only. T is a q-triangle,
Y the cyclic triangle, P the (q-1) parallelogram, all in plane coordinates."""
from functools import lru_cache
from math import comb

@lru_cache(None)
def cyclic_minimum(q,n):
    D=q*q+q+1
    cnt=[0]*D
    for a in range(n+1):
        for b in range(n+1-a):
            cnt[(a+(q+1)*b)%D]+=1
    return min(cnt)

def test(q):
    k=q-1; B=q*(q+1)//2; M=comb(q+2,3)
    types='TPY'
    base={'T':B+q-1,'P':q*q,'Y':B}
    heights={'T':q,'P':k,'Y':q+1}
    def cone(t,d,i):
        if i==0:return base[t]
        if i>=d:return 0
        if t=='P':return (k*(d-i)//d)**2
        if t=='T':return comb(q*(d-i)//d,2)
        return cyclic_minimum(q,(q*q+q+1)*(d-i)//d-2)
    def wide(x,y,g):
        w=g*heights[y]
        values=[]
        for l in range(w+1):
            b=[max(cone(x,l,q-i),cone(x,w-l,i)) for i in range(q)]
            maxoverlap=max(sum(min(u,g*q) for u in b[i::g]) for i in range(g))
            values.append(sum(b)+max(0,base[y]-maxoverlap))
        return min(values)
    def stack(x,y,dist):
        return sum(max(cone(x,dist,i),cone(y,dist,(-i)%q)) for i in range(q))
    v=min(max(wide(x,y,g),wide(y,x,g)) for x in types for y in types for g in range(2,q+1) if q%g==0)
    s=min(stack(x,y,q) for x in types for y in types)
    r=min(stack(x,y,2*q) for x in types for y in types)
    assert v>=M and r>=M
    for x in types:
        for y in types:
            if stack(x,y,q)<M:
                assert x==y=='Y' and q in (3,4)
                assert [cone(x,q,min(i,q-i)) for i in range(q)]==([6,1,1] if q==3 else [10,4,1,4])
    return q,M,v,s,r
if __name__=='__main__':
    print('q target wide stack-q stack-2q')
    for q in range(3,14): print(*test(q))
