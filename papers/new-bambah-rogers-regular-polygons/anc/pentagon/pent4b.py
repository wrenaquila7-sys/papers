# Parallel version of pent4.py with exact adaptive subdivision of the pieces that fail the plain pair test.
# Usage: pent4b.py C_NUM/C_DEN  NPROC  [tag]
import sys,time,json,os,pickle
from fractions import Fraction as Fr
from multiprocessing import Pool
from q5 import *
from cells import Poly,PENT,cross,sub,add,neg
from dd import *
from pent4 import tri_constraints,cell_rows,cut
P=PENT; U=P.U; nU=len(U); L=100
def setup():
    D=5
    box=[[q(L)]+[q(1) if i==j else q(0) for j in range(4)] for i in range(4)]+[[q(L)]+[q(-1)]*4]
    rays=cone_from([zrow(r) for r in box],D); nb=D
    for r in tri_constraints(P): rays=add_con(rays,zrow(r),1<<nb); nb+=1
    assert not any(t&31 for _,t in rays)
    cells=[]
    for k in range(nU):
        for l in range(nU):
            bx=[[q(L)]+[q(1) if i==j else q(0) for j in range(2)] for i in range(2)]+[[q(L)]+[q(-1)]*2]
            R=cone_from([zrow(r) for r in bx],3)
            rr=[[h,-a,-bb] for a,bb,h in U[k][2]]+[[h,a,bb] for a,bb,h in U[l][2]]
            R,_=cut(R,[zrow(r) for r in rr],3)
            if R and rank(verts(R))==2: cells.append((k,l))
    return rays,nb,cells
half=Fr(1,2)
def evalq(cl,x,c):
    e1=(x[0],x[1]); e2=(x[2],x[3]); e3=neg(add(e1,e2)); s=q(0)
    for (k,l),e in zip(cl,(e1,e2,e3)): s=s+P.phi(k,l,e)
    return cross(e1,e2)/2+c*s
def is_cw(W):
    n=len(W)
    return all((cross((W[i][0],W[i][1]),(W[j][2],W[j][3]))+cross((W[j][0],W[j][1]),(W[i][2],W[i][3]))).sign()<=0 for i in range(n) for j in range(i,n))
def pairtest(W,cl,c,twoM):
    n=len(W); qv=[evalq(cl,w,c) for w in W]; nf=0; w=None; tight=[]; np=0; wp=None; eq=0
    for i in range(n):
        for j in range(i,n):
            np+=1
            if i==j: val=qv[i]*2
            else:
                m=tuple((a+b)*half for a,b in zip(W[i],W[j])); val=evalq(cl,m,c)*4-qv[i]-qv[j]
            df=twoM-val; s=df.sign(); f=float(df)/2
            if s<0:
                nf+=1
                if wp is None or f<wp[0]: wp=(f,i,j)
            elif s==0:
                eq+=1
                if i==j: tight.append(W[i])
            else:
                if w is None or f<w: w=f
    return nf,w,tight,np,wp,eq
def work(a):
    idx,cstr=a; c=q(Fr(cstr)); M=M_OVERRIDE if M_OVERRIDE is not None else S5-Q5(3,0,2); twoM=M*2
    rays,nb,cells=G0
    k1,l1=cells[idx]; st=dict(pieces=0,lower=0,cw=0,plain=0,plain_fail=0,sub=0,subcw=0,pairs=0,maxdepth=0,eq=0,unresolved=0); worst=None; tight=set(); unres=[]; viol=[]; vols=[]
    RR={}
    def rows(w,k,l):
        if (w,k,l) not in RR: RR[w,k,l]=[zrow(r) for r in cell_rows(U[k][2],w)+cell_rows(U[l][2],-w)]
        return RR[w,k,l]
    A,na=cut(rays,rows(1,k1,l1),nb)
    if not A: return idx,st,worst,[],[],[],[]
    def rec(R,bit,cl,depth):
        nonlocal worst
        W=verts(R); st['maxdepth']=max(st['maxdepth'],depth)
        if is_cw(W):
            st['cw' if depth==0 else 'subcw']+=1; return
        nf,w,t,np,wp,eq=pairtest(W,cl,c,twoM); st['pairs']+=np
        if nf==0:
            st['plain' if depth==0 else 'sub']+=1; st['eq']+=eq
            if w is not None and (worst is None or w<worst): worst=w
            for x in t: tight.add(x)
            return
        if depth==0: st['plain_fail']+=1
        f,i,j=wp
        # genuine violation at a vertex that is counter-clockwise?
        if i==j and cross((W[i][0],W[i][1]),(W[i][2],W[i][3])).sign()>=0:
            viol.append((f,cl,[float(x) for x in W[i]])); return
        if depth>=14: st['unresolved']+=1; unres.append((f,cl)); return
        if i==j:    # violating clockwise vertex: cut it off from the farthest vertex
            dd_=[sum(abs(float(a)-float(b)) for a,b in zip(W[i],v)) for v in W]; j=dd_.index(max(dd_))
        gaps=[abs(float(a)-float(b)) for a,b in zip(W[i],W[j])]; k=gaps.index(max(gaps))
        mid=Fr((float(W[i][k])+float(W[j][k]))/2).limit_denominator(64 if gaps[k]>0.1 else 4096)
        h1=[q(mid)]+[q(-1) if m==k else q(0) for m in range(4)]; h2=[q(-mid)]+[q(1) if m==k else q(0) for m in range(4)]
        for h in (h1,h2):
            R2=add_con(R,zrow(h),1<<bit)
            if R2 and len(R2)>=5 and rank(verts(R2))==4: rec(R2,bit+1,cl,depth+1)
    for k2,l2 in cells:
        B,nbb=cut(A,rows(2,k2,l2),na)
        if not B or len(B)<5: continue
        for k3,l3 in cells:
            if any(all(sgn(*dot(h,v))<0 for v,_ in B) for h in rows(3,k3,l3)): continue
            Cc,nc=cut(B,rows(3,k3,l3),nbb)
            if not Cc or len(Cc)<5: continue
            W=verts(Cc)
            if rank(W)<4: st['lower']+=1; continue
            st['pieces']+=1; cl=((k1,l1),(k2,l2),(k3,l3)); vols.append((cl,[[float(x) for x in w] for w in W]))
            rec(Cc,nc,cl,0)
    return idx,st,worst,list(tight),unres,viol,vols
G0=None
M_OVERRIDE=None
def init():
    global G0
    G0=setup()
if __name__=='__main__':
    c=sys.argv[1]; np_=int(sys.argv[2]); tag=sys.argv[3] if len(sys.argv)>3 else 'x'
    G0=setup(); print('cells',len(G0[2]),'D4 rays',len(G0[0]),flush=True)
    t0=time.time(); tot={}; worst=None; tight=set(); unres=[]; viol=[]; vols=[]
    os.nice(10)
    with Pool(np_,initializer=init) as pool:
        for idx,st,w,t,un,vi,vo in pool.imap_unordered(work,[(i,c) for i in range(len(G0[2]))]):
            for k,v in st.items(): tot[k]=max(tot.get(k,0),v) if k=='maxdepth' else tot.get(k,0)+v
            if w is not None and (worst is None or w<worst): worst=w
            tight|=set(t); unres+=un; viol+=vi; vols+=vo
            print('cell',idx,G0[2][idx],st,'%.0fs'%(time.time()-t0),flush=True)
    print('c =',c,'M = sqrt5-3/2 =',5**.5-1.5); print('TOTAL',tot); print('smallest nonzero margin of an accepted pair: ',worst)
    print('violations at counter-clockwise vertices:',len(viol),sorted(viol)[:3]); print('unresolved:',len(unres),sorted(unres)[:3])
    print('tight vertices (e1,e2):',len(tight)); 
    for x in sorted(tight,key=lambda z:[float(y) for y in z]): print('   ',[round(float(y),9) for y in x],x)
    print('VERDICT:','(A) HOLDS on every counter-clockwise triangle' if not viol and not unres else 'NOT PROVED')
    assert not viol and not unres and len(tight)==30
