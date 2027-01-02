"""Small-degree homogeneous Bernstein arithmetic in an ambient simplex."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial,comb,lcm,prod
import operator
from r3geom import F

def mm(d):return [(k-j,j) for k in range(3,d+1,2) for j in range(k+1)]
@lru_cache(None)
def data(n):
    alpha=[tuple(s.count(i) for i in range(5)) for s in combinations_with_replacement(range(5),n)]
    ix={q:i for i,q in enumerate(alpha)}
    w=[factorial(n)//prod(factorial(i) for i in q) for q in alpha]
    return alpha,ix,w
def shift(q,i,j,t=1):
    u=list(q);u[i]-=t;u[j]+=t
    return tuple(u)
@lru_cache(None)
def paths(d):
    A,I,w=data(d)
    return [[(i,j,I[shift(q,i,j)],I[shift(q,j,i)]) for i in range(5) for j in range(i+1,5) if q[i] and q[j]] for q in A]
@lru_cache(None)
def split_rows(n,i,j):
    a,ix,w=data(n)
    return [[(ix[shift(q,i,j,k)],comb(q[i],k)<<(n-q[i])) for k in range(q[i]+1)] for q in a]

def split(b,d,i,j):
    return [sum(b[k]*c for k,c in row) for row in split_rows(d,i,j)]

def edge_for(b,d,k):
    # choose a pair with largest second difference
    cand=paths(d)[k]
    if not cand:return None
    return max(cand,key=lambda v:b[v[2]]+b[v[3]])[:2]

@lru_cache(None)
def mult_index(k):
    # from degree k-1 to k.  Unnormalised coefficients of powers
    A,I,w=data(k);prev=data(k-1)[0]
    return [[I[tuple(z+(1 if s==j else 0) for s,z in enumerate(q))] for q in prev] for j in range(5)]

def linmul(a,b,k):
    # a power coefficients, b linear form
    out=[0]*len(data(k)[0])
    for v,indices in zip(b,mult_index(k)):
        if v:
            for t,x in zip(indices,a):out[t]+=x*v
    return out

def prepare(d,c):
    assert all(type(t)==F for t in c)
    B=lcm(*(x.denominator for x in c))
    table={q:int(x*B) for q,x in zip(mm(d),c) if x}
    return B,table

def exact(S,d,out):
    # Coefficients of D+Psi in homogeneous simplex coordinates, normalised
    # to a single integer denominator. S has 5 rows (edge pair x0 y0 x1 y1).
    B,table=out
    H=lcm(*(v.denominator for t in S for v in t))
    x,y,u,v=zip(*[[int(t*H) for t in row] for row in S])
    P=[0]
    D=[(a-b)*B for a,b in zip(linmul(x,v,2),linmul(y,u,2))]
    # For each vector build p(x,y) = sum c_{n,j} x^{n-j} y^j at each degree.
    poly=[[0]*len(data(k)[0]) for k in range(d+1)]
    for a,b,sgn in ((x,y,1),(u,v,1),(tuple(s+t for s,t in zip(x,u)),tuple(s+t for s,t in zip(y,v)),-1)):
        ys=[[1]]
        for k in range(1,d+1):ys.append(linmul(ys[-1],b,k))
        for k in range(3,d+1,2):
            acc=[table.get((k,0),0)]
            # Horner expression using decreasing powers of x
            for j in range(1,k+1):
                acc=linmul(acc,a,j)
                z=table.get((k-j,j),0)
                if z:acc=[r+z*s for r,s in zip(acc,ys[j])]
            poly[k]=[r+sgn*s for r,s in zip(poly[k],acc)]
    p=D
    for k in range(3,d+1):
        p=linmul(p,[H]*5,k)
        if k%2:p=[s+t for s,t in zip(p,poly[k])]
    fac=factorial(d)
    b=[v*(fac//w) for v,w in zip(p,data(d)[2])]
    return b,B*H**d*fac

def exact_tree(b,den,d,maxdepth=50,maxnodes=5000):
    # return (# nodes, max depth, # terminals with contact). Raise on failure.
    I=data(d)[1]
    vertex=[I[tuple(d*int(i==j) for i in range(5))] for j in range(5)]
    queue=[(b,den,0)];count=deep=hits=0
    while queue:
        p,M,h=queue.pop();count+=1;deep=max(deep,h)
        top=max(p);low=min(p)
        if max(top,-low)<=M:
            # Any non-vertex equality forces equality on a whole edge.
            signs=[p[i] for i in vertex]
            for i,x in enumerate(signs):
                if abs(x)==M:
                    for j in range(i):
                        if signs[j]==x:
                            assert any(p[k]!=x for k,c in split_rows(d,i,j)[vertex[i]])
            hits+=int(M in signs or -M in signs)
            continue
        if top>=-low:q=p;k=p.index(top)
        else:q=[-x for x in p];k=p.index(low)
        pair=edge_for(q if top< -low else [-x for x in p],d,k) if top>=-low else edge_for(p,d,k)
        # Largest concavity of sign*F = largest convexity of its gap
        if pair is None or h>=maxdepth or count>maxnodes:
            raise ValueError('Bernstein failure',count,h,(max(top,-low)-M)/M, data(d)[0][k])
        i,j=pair
        left=split(p,d,i,j)
        assert abs(left[vertex[i]])!=M<<d
        queue.append((left,M<<d,h+1))
        queue.append((split(p,d,j,i),M<<d,h+1))
    return count,deep,hits
