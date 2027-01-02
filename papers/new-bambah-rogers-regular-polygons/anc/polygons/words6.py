from itertools import product
from fractions import Fraction as F
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def area(e):
    v=(0,0);s=0
    for x in e:s+=det(v,x);v=add(v,x)
    assert v==(0,0)
    return F(s,2)
def tri(e):return [add(x,y) for x,y in zip(e[::2],e[1::2])]
def calc(v,cs):
    H=v+[(-a,-b) for a,b in v]
    idx=sum(([i]*c for i,c in enumerate(cs)),[])
    z=[H[i] for i in idx]
    k=len(z)//2
    g=[3-(j-i) for i,j in zip(idx,idx[1:]+[idx[0]+6])]
    raw=area(z)
    def sec(i,d):return F(sum(det(H[(i-j)%6],H[(i-j-1)%6]) for j in range(d)),-2)
    return area(H),raw,g,[(area(tri(z[l:]+z[:l])),sum(sec(idx[i],g[i]) for i in range(1-l,2*k,2))) for l in range(2)]
if __name__=='__main__':
    for cs in ((1,1,0)*2,(1,1,1)*2,(2,1,0)*2,(2,0,1)*2,(2,2,1)*2,(2,0)*3):
        print(cs)
        for v in [[(2,0),(1,1),(-1,1)],[(5,0),(2,6),(-2,5)],[(4,0),(2,4),(-3,3)]]:
            print(calc(v,cs))
            if cs==(2,0)*3:break
