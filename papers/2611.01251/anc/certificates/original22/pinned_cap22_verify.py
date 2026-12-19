"""Outward verification with one prescribed small prime.

The output gives the ordinary and signed row corrections as exact interval
calculations at scale 10^8. The two input sources for the integer polynomial
product are fixed_cap22_product.c and fixed_cap22_verify.py.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import numpy as np
from fixed_cap22_verify import (SCALE,cell,conv,fraciv,imul,leq,parts,plus,
    posconv,ratarray,sub,test_product,total)

kernel_store = dict

def signedconv(signed,positive):
    lo,hi=signed;p,q=positive
    a=conv(np.maximum(lo,0),p,0)-conv(np.maximum(-lo,0),q,1)
    b=conv(np.maximum(hi,0),q,1)-conv(np.maximum(-hi,0),p,0)
    return a,b

def interval_product(x,y,div):
    maxi=lambda arr:max(abs(int(arr.min())),abs(int(arr.max())))
    wide=max(map(maxi,x))*max(map(maxi,y))>=2**61
    p=[(a.astype(object) if wide else a)*b for a in x for b in y]
    lo=np.minimum.reduce(p)//div;hi=-((-np.maximum.reduce(p))//div)
    assert max(maxi(lo),maxi(hi))<2**59
    return np.asarray(lo,dtype=np.int64),np.asarray(hi,dtype=np.int64)

def add(x,y,k=1):
    # All summands are outward integer bounds in units of SCALE.
    assert max(max(abs(int(a.min())),abs(int(a.max()))) for a in x)<2**58
    assert max(max(abs(int(a.min())),abs(int(a.max()))) for a in y)*abs(k)<2**58
    return plus(x,y,k)

def iv_div(num,den):
    assert min(den)>0
    return imul(num,(1/den[1],1/den[0]))

def twice_box(step,gap):
    return tuple(np.r_[np.zeros(gap,dtype=np.int64),v[gap:]] for v in step)

def meshkernels(cuts,cols,M,keep):
    vs=sorted({v for r in cols for v in parts(r)},key=lambda v:(sum(v),v))
    kk=len(cuts)-1; zz=(0,)*kk
    K=kernel_store();raw=kernel_store()
    zero=np.zeros(M+1,dtype=np.int64);zzgrid=(zero,zero)
    for v in vs[1:]:
        i=next(i for i in range(kk) if v[i]); u=list(v);u[i]-=1;u=tuple(u)
        if u==zz:
            lo=np.zeros(M,dtype=np.int64);hi=lo.copy()
            ix=np.arange(cuts[i],cuts[i+1])
            lo[ix]=SCALE*M//(ix+1);hi[ix]=-((-SCALE*M)//ix)
            K[v]=lo,hi
        else:
            e=tuple(int(o==i) for o in range(kk))
            a,b=posconv(K[u],K[e]);raw[v]=a//v[i],-((-b)//v[i])
            K[v]=cell(raw[v])
    L=kernel_store();L[zz]=zzgrid;Tend={zz:(0,0)};T=kernel_store()
    for d in vs[1:]:
        if sum(d)==1 or total(d,cuts[1:])<=M//2:
            raw.pop(d,None);L[d]=zzgrid;Tend[d]=(0,0)
            if d in keep:T[d]=zzgrid
            continue
        fv=raw.pop(d)
        l=fv
        t=add(fv,fv,(-1)**sum(d)) if d in keep else None
        te=plus((int(fv[0][-1]),int(fv[1][-1])),(int(fv[0][-1]),int(fv[1][-1])),(-1)**sum(d))
        for v in parts(d):
            if v==zz or v==d or total(v,cuts[:-1])>=M//2:continue
            w=sub(d,v)
            if total(w,cuts[1:])<=M//2:continue
            cv=posconv(K[v],twice_box(K[w],M//2))
            l=add(l,cv,(-1)**sum(v))
            te=plus(te,(int(cv[0][-1]),int(cv[1][-1])),(-2)**sum(v))
            if t is not None:t=add(t,cv,(-2)**sum(v))
        L[d]=l;Tend[d]=te
        if t is not None:T[d]=t
    return vs,K,L,Tend,T

def rmq(lo,hi):
    low=[lo];high=[hi];width=1
    while width*2<=len(lo):
        low.append(np.minimum(low[-1][:-width],low[-1][width:]))
        high.append(np.maximum(high[-1][:-width],high[-1][width:]))
        width*=2
    def query(a,b):
        assert np.all(b>=a) and np.all(a>=0) and np.all(b<len(lo))
        ln=b-a+1
        lev=np.floor(np.log2(ln)).astype(int)
        # The float is only a proposed index. Certify it exactly.
        assert np.all((1<<lev)<=ln) and np.all(ln<(2<<lev))
        aa=np.empty_like(a);bb=aa.copy()
        for i in np.unique(lev):
            k=lev==i;l=a[k];r=b[k]+1-(1<<i)
            aa[k]=np.minimum(low[i][l],low[i][r]);bb[k]=np.maximum(high[i][l],high[i][r])
        return aa,bb
    return query

def verify(fname,M):
    dat=json.loads(Path(fname).read_text());target=F(str(dat['target']))
    co={tuple(map(int,s.split(','))):F(str(v)) for s,v in dat['coefficients'].items()}
    cuts=[F(z*M,dat['denominator']) for z in dat['cuts']]
    assert all(x.denominator==1 for x in cuts)
    cuts=list(map(int,cuts));eta,alpha=cuts[:2];half=M//2
    assert 2*eta>=alpha and cuts[-1]==half
    zero=tuple(0 for _ in cuts[1:]);one=(1,)+zero[1:]
    keep={sub(r,one) for r in co if r[0]}
    vs,K,L,te,T=meshkernels(cuts,co,M,keep)
    del K
    # R_j is the exponential kernel of j rough components, ignoring their
    # subdivision into coefficient bins in the scalar correction profile.
    prof={'23':{2:1,3:-1},'3':{3:-1},'all':{j:1 for j in range(2,M//alpha+1)},
          'alt':{j:(-1)**j for j in range(2,M//alpha+1)}}[dat['profile']]
    jmax=max(prof)
    _,R0,L0,_,T0=meshkernels([alpha,half],[(jmax,)],M,{(j,) for j in prof})
    R={j:R0[(j,)] for j in range(1,jmax+1)}
    LR={j:L0[(j,)] for j in range(jmax+1)}
    ix=np.arange(eta,alpha);res=M-ix-1
    # Use the entire residual cell [1-(i+1)/M,1-i/M].
    num=(np.zeros(len(ix),dtype=np.int64),np.zeros(len(ix),dtype=np.int64))
    den=(np.zeros(len(ix),dtype=np.int64),np.zeros(len(ix),dtype=np.int64))
    for r,c in co.items():
        if not r[0]:continue
        t=T[sub(r,one)];a,b=cell(t);tpart=ratarray(a[res],b[res],c,c)
        num=add(num,tpart,-1)
    for j,w in prof.items():
        a,b=cell(T0[(j,)])
        den=add(den,(a[res],b[res]),w)
    assert den[0].min()>0
    # SCALE * (integer / integer) is below int64 by an explicit test.
    assert max(np.max(np.abs(v)) for v in num)<2**61//SCALE
    candlo=[a*SCALE//b for a in num for b in den]
    candhi=[-((-a*SCALE)//b) for a in num for b in den]
    h=(np.minimum.reduce(candlo),np.maximum.reduce(candhi))
    hquery=rmq(*h)
    H0=(np.zeros(M,dtype=np.int64),np.zeros(M,dtype=np.int64))
    H0[0][ix]=np.minimum(h[0]*M//ix,h[0]*M//(ix+1))
    H0[1][ix]=np.maximum(-((-h[1]*M)//ix),-((-h[1]*M)//(ix+1)))
    print('mesh',M,'free coefficients',len(co),'diagonal',den[0].min()/SCALE,den[1].max()/SCALE,
          'h enclosure',h[0].min()/SCALE,h[1].max()/SCALE,flush=True)
    # One tagged kernel h(x)/x, and j untagged rough components.
    J={0:H0};JG={}
    for j in range(1,jmax+1):
        JG[j]=signedconv(H0,R[j]);J[j]=cell(JG[j])
    zeroa=np.zeros(M+1,dtype=np.int64);zeroiv=(zeroa,zeroa)
    psi={0:zeroiv};th={0:(0,0)}
    for j in range(1,jmax+1):
        l=JG[j];t=add(JG[j],JG[j],(-1)**(j+1))
        for v in range(1,j):
            # J_{j-v} may be signed, so take it as signed argument.
            u=signedconv(twice_box(J[j-v],half),R[v])
            l=add(l,u,(-1)**v);t=add(t,u,(-2)**v)
        for v in range(j+1):
            if j-v<2:continue
            u=signedconv(J[v],twice_box(R[j-v],half))
            l=add(l,u,-(-1)**v);t=add(t,u,-2*(-2)**v)
        psi[j]=l;th[j]=(int(t[0][-1]),int(t[1][-1]))
    maxb=M//(2*alpha)
    ordinary={};pinned={}
    for b in range(maxb+1):
        o=zeroiv;p=zeroiv
        for j,w in prof.items():
            if j<b:continue
            o=add(o,psi[j-b],w);p=add(p,LR[j-b],w)
        ordinary[b]=o;pinned[b]=p
    tglobal=(F(0),F(0))
    for r,c in co.items():tglobal=plus(tglobal,fraciv(te[r]),c)
    for j,w in prof.items():tglobal=plus(tglobal,fraciv(th[j]),w)
    g=max((r for r in co if not r[0]),key=lambda r:min(abs(v) for v in te[r]) if te[r][0]*te[r][1]>0 else 0)
    den=fraciv(te[g]);assert den[0]*den[1]>0
    ts=imul((-tglobal[1],-tglobal[0]),(1/den[1],1/den[0]))
    iv={r:(v,v) for r,v in co.items()};iv[g]=plus(iv[g],ts)
    prime=fraciv((ordinary[0][0][-1],ordinary[0][1][-1]))
    for r,c in iv.items():
        prime=plus(prime,imul(c,fraciv((L[r][0][-1],L[r][1][-1]))))
    prime=(-prime[1],-prime[0])
    print('empty parity correction',g,tuple(map(float,ts)),'prime',tuple(map(float,prime)),flush=True)
    assert prime[1]<0
    # Include all feasible free boxes, also those with zero stored coefficient.
    def vsall(cost,budget):
        if not cost:yield ();return
        for n in range(budget//cost[0]+1):
            for v in vsall(cost[1:],budget-n*cost[0]):yield (n,)+v
    allv=list(vsall(cuts[:-1],M));flo=F(0);fhi=F(0);worst=None
    for r in allv:
        if not total(r,cuts[:-1])<M<total(r,cuts[1:]):continue
        a,b=iv.get(r,(F(0),F(0)));w=prof.get(sum(r[1:]),0)
        if r[0]==1 and w:
            l=max(eta,M-total(r[1:],cuts[2:]));u=min(alpha,M-total(r[1:],cuts[1:-1]))
            if u<=l:continue
            ha=int(h[0][l-eta:u-eta].min());hb=int(h[1][l-eta:u-eta].max())
            a,b=plus((a,b),fraciv((ha,hb)),w)
        flo=min(flo,a);fhi=max(fhi,b)
    print('free interval',float(flo),float(fhi),flush=True)
    obs=0
    for z in allv:
        if z==zero or total(z,cuts[:-1])>=half:continue
        i0=max(half,M-total(z,cuts[1:]));i1=M-total(z,cuts[:-1])
        if i1<=i0:continue
        ys=np.arange(i0,i1);ng=len(ys);v0=np.zeros(ng+1,dtype=np.int64)
        grid=(v0,v0);b=sum(z[1:])
        if z[0]==0:grid=tuple(t[i0:i1+1] for t in ordinary[b])
        for r,cer in iv.items():
            if leq(z,r):
                a,e=L[sub(r,z)];grid=add(grid,ratarray(a[i0:i1+1],e[i0:i1+1],*cer))
        val=cell(grid)
        if z[0]==1:
            # A cell with only a boundary-touching x may be included by
            # either trace at eta or alpha. Enclosing extra traces is valid.
            xl=np.maximum(eta,M-(ys+1)-total(z[1:],cuts[2:]))
            xh=np.minimum(alpha,M-ys-total(z[1:],cuts[1:-1]))
            ok=xl<=xh
            if not np.any(ok):continue
            ys=ys[ok];val=tuple(t[ok] for t in val)
            xl=np.clip(xl[ok]-1,eta,alpha-1)-eta;xh=np.clip(xh[ok],eta,alpha-1)-eta
            hp=hquery(xl,xh);p=cell(pinned[b])
            boost=interval_product(hp,(p[0][ys],p[1][ys]),SCALE)
            val=add(val,boost)
        # Giant value is minus y times the bracket.
        low,high=interval_product((-val[1],-val[0]),(ys,ys+1),M)
        lb=F(int(low.min()),SCALE);ub=F(int(high.max()),SCALE)
        if lb<flo:worst=(z,ys[int(np.argmin(low))]/M)
        flo=min(flo,lb);fhi=max(fhi,ub);obs+=len(ys)
    cap=1+fhi/(-prime[1])
    print('observed cells',obs,'nonprime interval',float(flo),float(fhi),'worst lower',worst,'cap upper',float(cap),flush=True)
    print('exact positivity reserve',flo-prime[1],'exact cap reserve',target-cap,flush=True)
    ok=flo>prime[1] and cap<target
    print('PASS' if ok else 'NOT CERTIFIED',flush=True)
    return ok
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('table');p.add_argument('mesh',type=int);a=p.parse_args()
    test_product();raise SystemExit(not verify(a.table,a.mesh))
