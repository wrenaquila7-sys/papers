"""Two-pair test for the particular symmetric kite, using rational reflection."""
import r3geom as geo
import r3verify as ver
from r3verify import *
C0=canonical([(0,0),(5,-3),(13,0),(5,3)])
P0=canonical([('49/4','9/32'),('5/2','3/2'),('13/2','-39/16')])
Q0=canonical([(0,0),('39/4','-39/32'),('23/4','87/32')])
def reflect(X):return tuple((x,-y) for x,y in X[::-1])
C,P,Q=normalize(C0,P0,Q0)
U=normalize(C0,P0,reflect(P0))[2]
V=normalize(C0,P0,reflect(Q0))[2]
def anchors(P1,Q1):
    assert P1==P and Q1==Q
    yield from images(P,Q)
    yield from images(U,V)
def relation(d):
    # Directed edges transform by reflection and reversal (x,y) -> (-x,y) in original coordinates.
    E=edges(P0)[:2]
    x1,x2=normalize(C0,P0,tuple((-x,y) for x,y in E))[2]
    for k in range(3,d+1,2):
        for j in range(k+1):
            v=add(x1,mul(j,x2))
            yield [F(0) if a+b!=k else v[0]**a*v[1]**b-j**b for a,b in mm(d)]
def verify_kite(path):
    r,C1,P1,Q1,d,c,a=read(path)
    assert canonical(r['C'])==C0 and canonical(r['P'])==P0 and canonical(r['Q'])==Q0
    check(C,U,V)
    assert all(sum(z*t for z,t in zip(c,row))==0 for row in relation(d))
    assert len(set(anchors(P,Q)))==24
    assert len(set(x for tri in [P,Q,U,V] for x in edges(tri)))==12
    geo.images=ver.images=anchors
    print('kite determinant',a,'degree',d,'jets',jets(path),flush=True)
    print('kite exact nodes depth contact-leaves simplices',verify(path))
if __name__=='__main__':verify_kite('sym3/kite.json')
