# Exact certificate for the regular pentagon, in the 4-dimensional space of edge pairs (e1,e2).
#   D4 = {(e1,e2): the triangle 0, e1, e1+e2 fits in a translate of C}, cut by the cells of e1, e2, e3=-e1-e2 on which phi_mid is polynomial.
#   On each piece F = (1/2)e1 x e2 + c*(phi(e1)+phi(e2)+phi(e3)) is ONE quadratic polynomial q; with vertices v_i of the piece,
#   B(v_i,v_j) = (4 q((v_i+v_j)/2) - q(v_i) - q(v_j))/2 <= M for all pairs  ==>  q <= M on the piece (degree-2 Bernstein form on the convex hull).
#   Pieces (or sub-pieces) on which e1 x e2 <= 0 throughout (pair test of the bilinear form) are clockwise and not needed.
import sys,time,json
from fractions import Fraction as Fr
from q5 import *
from cells import Poly,PENT,cross,sub,add,neg
from dd import *
def tri_constraints(P):
    """rows (b,-a) with b - a.(e1,e2) >= 0 describing D4"""
    n=P.n; rows=[]; import itertools
    for K in itertools.combinations(range(n),3):
        d=[P.d[k] for k in K]
        lam=[cross(d[1],d[2]),cross(d[2],d[0]),cross(d[0],d[1])]
        s=[x.sign() for x in lam]
        if s in ([1,1,1],[-1,-1,-1]):
            if s[0]<0: lam=[-x for x in lam]
            rhs=sum((l*cross(P.V[k],P.d[k]) for l,k in zip(lam,K)),q(0))
            for I in itertools.product(range(3),repeat=3):
                if I[0]==I[1]==I[2]: continue
                # n_k.v = v x d_k ; v = A1*e1 + A2*e2 with (A1,A2)=(0,0),(1,0),(1,1)
                co=[q(0)]*4
                for l,k,i in zip(lam,K,I):
                    a1=1 if i>=1 else 0; a2=1 if i==2 else 0
                    nx,ny=P.d[k][1],-P.d[k][0]
                    co[0]=co[0]+l*a1*nx; co[1]=co[1]+l*a1*ny; co[2]=co[2]+l*a2*nx; co[3]=co[3]+l*a2*ny
                rows.append([rhs]+[-x for x in co])
    return rows
def cell_rows(H,which):
    """constraints n.e<=h for e=e1,e2,e3=-(e1+e2), or -e"""
    out=[]
    for a,b,h in H:
        if which==1: out.append([h,-a,-b,q(0),q(0)])
        elif which==-1: out.append([h,a,b,q(0),q(0)])
        elif which==2: out.append([h,q(0),q(0),-a,-b])
        elif which==-2: out.append([h,q(0),q(0),a,b])
        elif which==3: out.append([h,a,b,a,b])
        elif which==-3: out.append([h,-a,-b,-a,-b])
    return out
def cut(rays,rows,nbit):
    for h in rows:
        rays=add_con(rays,h,1<<nbit); nbit+=1
        if not rays: return rays,nbit
        if all(v[0]==(0,0) for v,_ in rays): return [],nbit
    return rays,nbit
def main(c,M,P=PENT,verbose=True,maxsub=0,dump=None):
    t0=time.time(); D=5; L=100
    box=[[q(L)]+[q(1) if i==j else q(0) for j in range(4)] for i in range(4)]+[[q(L)]+[q(-1)]*4]
    rays=cone_from([zrow(r) for r in box],D); nb=D
    rows=tri_constraints(P)
    for r in rows: rays=add_con(rays,zrow(r),1<<nb); nb+=1
    V=verts(rays)
    if verbose: print('D4: %d inequalities, %d vertices, affine dim %d; box tight: %s'%(len(rows),len(V),rank(V),any(t&31 for _,t in rays)),flush=True)
    U=P.U; nU=len(U)
    # full-dimensional cells U_k n (-U_l)
    cells=[]
    for k in range(nU):
        for l in range(nU):
            bx=[[q(L)]+[q(1) if i==j else q(0) for j in range(2)] for i in range(2)]+[[q(L)]+[q(-1)]*2]
            R=cone_from([zrow(r) for r in bx],3); b=3
            rr=[[h,-a,-bb] for a,bb,h in U[k][2]]+[[h,a,bb] for a,bb,h in U[l][2]]
            R,_=cut(R,[zrow(r) for r in rr],b)
            if R and rank(verts(R))==2: cells.append((k,l,len(R)))
    if verbose: print('full-dimensional cells of the e-plane:',len(cells),flush=True)
    R1={};R2={};R3={}
    for k,l,_ in cells:
        R1[k,l]=[zrow(r) for r in cell_rows(U[k][2],1)+cell_rows(U[l][2],-1)]
        R2[k,l]=[zrow(r) for r in cell_rows(U[k][2],2)+cell_rows(U[l][2],-2)]
        R3[k,l]=[zrow(r) for r in cell_rows(U[k][2],3)+cell_rows(U[l][2],-3)]
    half=Fr(1,2); c=q(c); twoM=M*2
    stats=dict(pieces=0,lower=0,pairs=0,fail=0,cw=0,eq=0); worst=None; fails=[]; tight={}
    vol=0.0
    def evalq(cl,x):
        e1=(x[0],x[1]); e2=(x[2],x[3]); e3=neg(add(e1,e2))
        s=q(0)
        for (k,l),e in zip(cl,(e1,e2,e3)): s=s+P.phi(k,l,e)
        return cross(e1,e2)/2+c*s
    for k1,l1,_ in cells:
        A,na=cut(rays,R1[k1,l1],nb)
        if not A: continue
        for k2,l2,_ in cells:
            B,nbb=cut(A,R2[k2,l2],na)
            if not B or len(B)<5: continue
            for k3,l3,_ in cells:
                # quick reject: some constraint negative at every ray
                rej=False
                for h in R3[k3,l3]:
                    if all(sgn(*dot(h,v))<0 for v,_ in B): rej=True;break
                if rej: continue
                Cc,_=cut(B,R3[k3,l3],nbb)
                if not Cc or len(Cc)<5: continue
                W=verts(Cc)
                if rank(W)<4: stats['lower']+=1; continue
                stats['pieces']+=1
                cl=((k1,l1),(k2,l2),(k3,l3))
                if dump is not None: dump.append((cl,W))
                n=len(W)
                # clockwise piece?
                if all((cross((W[i][0],W[i][1]),(W[j][2],W[j][3]))+cross((W[j][0],W[j][1]),(W[i][2],W[i][3]))).sign()<=0 for i in range(n) for j in range(i,n)):
                    stats['cw']+=1; continue
                qv=[evalq(cl,w) for w in W]; bad=False
                for i in range(n):
                    for j in range(i,n):
                        stats['pairs']+=1
                        if i==j: val=qv[i]*2
                        else:
                            m=tuple((a+b)*half for a,b in zip(W[i],W[j])); val=evalq(cl,m)*4-qv[i]-qv[j]
                        df=twoM-val; s=df.sign()
                        if s<0: bad=True; stats['fail']+=1
                        elif s==0:
                            stats['eq']+=1
                            if i==j: tight[W[i]]=1
                        f=float(df)/2
                        if s!=0 and (worst is None or f<worst[0]): worst=(f,cl,i,j)
                if bad: fails.append(cl)
        if verbose: print('  e1 cell',(k1,l1),stats,'%.0fs'%(time.time()-t0),flush=True)
    return stats,worst,fails,list(tight),cells
if __name__=='__main__':
    c=Fr(sys.argv[1]) if len(sys.argv)>1 else Fr(43,100)
    M=S5-Q5(3,0,2)
    dump=[] if len(sys.argv)>2 else None
    st,w,fa,ti,cells=main(c,M,dump=dump)
    print('c =',c,'M = sqrt5-3/2 =',float(M)); print(st); print('smallest nonzero margin',w)
    print('pieces with a failing pair:',len(fa)); print('tight vertices (F=M):',[[round(float(x),6) for x in t] for t in ti])
    if dump is not None:
        import pickle; pickle.dump(dump,open(sys.argv[2],'wb'))
