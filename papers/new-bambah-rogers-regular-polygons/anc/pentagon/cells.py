# Cells of the edge plane on which phi_mid is polynomial, for a strictly convex-position polygon C without parallel edges.
# For e, the "upper" chord of length |e| parallel to e starts on edge i and ends on edge j (lines of i,j meet to the LEFT of e).
# U_ij = edge_j - edge_i (parallelogram); x_+(e) = C_i + s(e) d_i, s affine in e.  Lower chord of e = reversed upper chord of -e.
# psi(e) = (1/2) e x x_+(e);  phi_mid(e) = (psi(e) - psi(-e))/2.
from q5 import *
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
class Poly:
    def __init__(P,V):
        P.V=[(q(x),q(y)) for x,y in V]; n=P.n=len(V)
        P.d=[sub(P.V[(i+1)%n],P.V[i]) for i in range(n)]
        P.U=[]   # upper cells: (i,j, [ (nx,ny,h) : n.e<=h ]*4 , s as (c0,cx,cy))
        for i in range(n):
            for j in range(n):
                if i==j: continue
                di,dj=P.d[i],P.d[j]; w=cross(di,dj)
                if w.sign()<0:                       # lines meet left of p->q  (interior is left of every d)
                    W=sub(P.V[j],P.V[i])
                    # s = (W x dj - e x dj)/w , t = (e x di - W x di)/(-w)... derived from e = W + t dj - s di
                    # e x dj = W x dj - s di x dj  ;  e x di = W x di + t dj x di = W x di - t w
                    iw=w.inv()
                    s=(cross(W,dj)*iw, -dj[1]*iw, dj[0]*iw)        # e x dj = ex*dj_y - ey*dj_x
                    t=(cross(W,di)*iw, -di[1]*iw, di[0]*iw)        # t = (W x di - e x di)/w
                    H=[]
                    for f in (s,t):
                        H.append((-f[1],-f[2],f[0]))               # f>=0  <=>  -(fx ex+fy ey) <= f0
                        H.append((f[1],f[2],1-f[0]))               # f<=1
                    P.U.append((i,j,H,s))
    def area(P): return sum((cross(P.V[i],P.V[(i+1)%P.n]) for i in range(P.n)),q(0))/2
    def psi(P,k,e):
        i,j,H,s=P.U[k]; sv=s[0]+s[1]*e[0]+s[2]*e[1]
        x=(P.V[i][0]+sv*P.d[i][0],P.V[i][1]+sv*P.d[i][1]); return cross(e,x)/2
    def find(P,e):
        return [k for k,(i,j,H,s) in enumerate(P.U) if all(a*e[0]+b*e[1]<=h for a,b,h in H)]
    def phi(P,k,l,e): return (P.psi(k,e)-P.psi(l,neg(e)))/2          # e in U_k, -e in U_l
    def phi_direct(P,e):
        # definition: (1/4)(max+min) of e x x over C n (C-e); exact clipping
        poly=list(P.V)
        for i in range(P.n):
            a,d=P.V[i],P.d[i]
            # inside C : d x (x-a) >= 0 ; inside C-e : d x (x+e-a) >= 0
            val=[cross(d,sub(add(p,e),a)) for p in poly]; out=[]; m=len(poly)
            for r in range(m):
                p,p2=poly[r],poly[(r+1)%m]; u,v=val[r],val[(r+1)%m]
                if u.sign()>=0: out.append(p)
                if u.sign()*v.sign()<0:
                    t=u/(u-v); out.append((p[0]+t*(p2[0]-p[0]),p[1]+t*(p2[1]-p[1])))
            poly=out
            if not poly: return None
        vals=[cross(e,p) for p in poly]; M=max(vals); m=min(vals)
        return (M+m)/4
PENT=Poly([(0,0),(1,0),(G,1),(1,G),(0,1)])
if __name__=='__main__':
    import random
    random.seed(7); P=PENT
    print('area C',float(P.area()),'= (g+2)/2',P.area()==(G+2)/2)
    print('upper cells (i,j):',[(i,j) for i,j,_,_ in P.U])
    tot=sum((-cross(P.d[i],P.d[j]) for i,j,_,_ in P.U),q(0))
    # area of C-C: exact convex hull of differences
    pts={sub(a,b) for a in P.V for b in P.V}
    pts=sorted(pts,key=lambda p:(float(p[0]),float(p[1])))
    def hull(pts):
        up=[];lo=[]
        for p in pts:
            while len(lo)>1 and cross(sub(lo[-1],lo[-2]),sub(p,lo[-2])).sign()<=0: lo.pop()
            lo.append(p)
        for p in reversed(pts):
            while len(up)>1 and cross(sub(up[-1],up[-2]),sub(p,up[-2])).sign()<=0: up.pop()
            up.append(p)
        return lo[:-1]+up[:-1]
    h=hull(pts); ah=sum((cross(h[i],h[(i+1)%len(h)]) for i in range(len(h))),q(0))/2
    print('C-C has',len(h),'vertices, area',float(ah),' sum of |d_i x d_j| over upper cells',float(tot),'equal:',ah==tot)
    from fractions import Fraction as Fr
    def rp():
        w=[random.randint(0,30)*random.randint(0,1) for _ in P.V]
        if sum(w)==0: w[0]=1
        S=sum(w); return (sum((v[0]*Fr(x,S) for v,x in zip(P.V,w)),q(0)),sum((v[1]*Fr(x,S) for v,x in zip(P.V,w)),q(0)))
    nc=0; multi=0
    for _ in range(4000):
        a,b=rp(),rp(); e=sub(b,a)
        K=P.find(e); L=P.find(neg(e)); assert K and L,(e,)
        d=P.phi_direct(e)
        for k in K:
            for l in L:
                assert P.phi(k,l,e)==d,(float(e[0]),float(e[1]),k,l); nc+=1
        multi+=(len(K)>1 or len(L)>1)
        assert P.phi_direct(neg(e))==-d
    print('phi_mid: cell polynomial = direct definition at',nc,'(point,cell) incidences over 4000 random chords;',multi,'on cell borders; oddness holds')
