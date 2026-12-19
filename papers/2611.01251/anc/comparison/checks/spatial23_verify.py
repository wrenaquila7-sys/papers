"""Outward real- and complex-line Fourier certificate with a centred hyperbolic weight."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
from mpmath import iv
import separate_groups21 as previous
from window_ballot21 import BASE, exact, sine_grid
from goldbach_spline23 import rational_spectrum

iv.dps=45
I=iv.mpf
LAM=F(27,20)

def cosh(x):
    return (iv.exp(x)+iv.exp(-x))/2

def hull(t,q):
    # Integral of sech(2 q z) over [-t/2,t/2].
    return iv.atan2((iv.exp(q*t)-iv.exp(-q*t))/2,I(1))/q

@lru_cache(maxsize=1)
def rounded_law():
    scale=1024
    maximum=11*scale
    unit=10**38
    lam=exact(LAM)
    weights=[0,0]+[int((unit*lam*j*iv.log(I(j)/(j-1))).a) for j in range(2,scale+1)]
    probabilities=[int((unit*scale**(-lam)).a)]
    for n in range(1,maximum+1):
        term=sum(weights[j]*probabilities[n-j] for j in range(2,min(n,scale)+1))
        probabilities.append(term//(n*unit))
    assert sum(probabilities)<=unit
    return scale,unit,probabilities

def hull_mean(rho,q,B,H,jump_scale=F(1)):
    scale,unit,probabilities=rounded_law()
    maximum=len(probabilities)-1
    lam=exact(LAM)
    K=10
    pmax=iv.pi/(2*q)
    rare=iv.exp(lam*previous.eu(I(3))-3*K)
    upper=(pmax*(1+rare)).b
    group=4
    for i in range(0,maximum+1,group):
        j=min(i+group-1,maximum)
        s=jump_scale*F(j+K,scale)
        d1=max(F(1),(F(1,2)-H/2)*B-s)
        d2=max(F(1),(B-s)/2)
        P=(previous.omega(d1)*previous.omega(d2)+
           previous.signed(d1)*previous.signed(d2))/2
        bar=exact(P*P)*hull(exact(s+rho),q)
        assert bar.b < pmax.a
        upper-=((pmax-bar)*sum(probabilities[i:j+1])/unit).a
    assert upper>0
    return upper.b

def gap_lower(rho,q,cells=2048):
    lam=exact(LAM)
    step=(1-rho)/cells
    total=I(0)
    for j in range(cells):
        lo=exact(rho+j*step)
        hi=exact(rho+(j+1)*step)
        v=I([lo.a,hi.b])
        # Use endpoint monotonicity for a nonnegative lower Riemann sum.
        atom=v**lam
        ms=2*(hi-exact(rho))**2/((lam+2)*(lam+3))
        var=(lam*(1-lo**2)/2+lam**2*(1-lo)**2)
        one=I(1)-atom
        ratio=( (1+hi)/2+lam*(1-lo) )/lo**(lam-1)
        if one.a>0:
            ratio=min(ratio.b,(var/one.a).b)
        middle=atom.a/cosh(q*iv.sqrt(ms))
        sides=2*max(I(0),one.a)/cosh(q*iv.sqrt(ms+ratio))
        pos=max(I(0),(1-exact(rho)/lo).a)
        total+=(pos**(1+lam)*(middle+sides)).a
    return (exact(step)*iv.exp(-lam*I('.577216'))*total/((1+lam)*iv.gamma(lam))).a

def geometric(rho,q,ib,H):
    previous.density_checks()
    total=hull_mean(rho,q,ib,H)
    sub=gap_lower(rho,q)
    d1=max(F(1),(F(1,2)-H/2)*ib)
    d2=max(F(1),ib/2)
    density=(previous.omega(d1)*previous.omega(d2)+
             previous.signed(d1)*previous.signed(d2))/2
    answer=(total-exact(density**2)*sub).b
    print('weighted hull upper',total,'mean gap lower',sub,'first factor square',answer,flush=True)
    return answer

def shifted_euler(q,rmax_over_B):
    lam=exact(LAM)
    result=I(0)
    for j in range(1,24):
        k=2*j
        result+=q**k/factorial(k)*(1/I(k)+rmax_over_B**k/(k*(k-1)))
    assert 0<q<=2 and 0<rmax_over_B<1
    result+=2*q**48/factorial(48)
    return (2*result/lam).b

def shifted_square(coeff,delta):
    ans=defaultdict(lambda:I(0))
    ch={i:cosh(i*delta/2) for i in range(2*max(coeff)+1)}
    for i,a in coeff.items():
        for j,b in coeff.items():
            c=exact(a*b/2)
            ans[abs(i-j)]+=c*ch[i+j]
            ans[i+j]+=c*ch[abs(i-j)]
    return ans

def spectra(table,den,ib,q,mesh,maximum_weight=None):
    radius,(coeff,square)=rational_spectrum(table)
    e=F(2,den)
    B=exact(1/(e*ib))
    delta=q/B
    shifted=shifted_square(coeff,delta)
    dy=iv.pi/BASE
    def primitive(series):
        const=series[0]
        if isinstance(const,F): const=exact(const)
        terms=[(k, (exact(c) if isinstance(c,F) else c)*2/k)
               for k,c in series.items() if k and c!=0]
        def evaluate(n):
            return const*dy*n+sum(c*sine_grid((n*k)%(4*BASE)) for k,c in terms)
        return evaluate
    real_primitive=primitive(square)
    shifted_primitive=primitive(shifted)
    lam=exact(LAM)
    coeffK=[exact(F(2*(-1)**(j+1),factorial(2*j)*(2*j-1)*(2*j))) for j in range(1,26)]
    scales=[(exact(r),exact(F(c,10000))*exact(r)**lam) for r,c in previous.SCALES]
    def energy_weight(yy):
        # Cin(By) is increasing and continuous at zero. On the small
        # interval evaluate at a larger positive point before bounding Ci.
        t=max(yy.b,I('.02')); v=t*B
        Z=t*iv.exp(min((2/v).b,(1/v+2/v**2).b))
        denominator=I(0)
        for r,c in scales:
            y=r*yy
            if y.b>16:continue
            zz=y*y
            val=coeffK[-1]
            for d in reversed(coeffK[:-1]):
                val=d+zz*val
            denominator+=c*iv.exp(-zz*val.b/lam)
        assert denominator.a>0
        return (Z**(2/lam)*iv.exp(lam*(1-I('.57721566')))/denominator).b
    kap=4/iv.pi
    J=600
    ac=(kap*I('.577216')+8/iv.pi*(sum(iv.log(n)/(4*n*n-1) for n in range(2,J+1))
             +(iv.log(J)+1)/(J*(4-I(1)/(J+1)**2)))).b
    def l1_weight(yy):
        t=max(I(8),(yy*B).b)
        return (iv.exp(ac+8/(iv.pi*t))*t**kap).b
    if maximum_weight is None:
        maximum_weight=lambda left:I(1)
    n=32;y0=dy*n
    near=exact(sum(abs(d)*F(k,2)**4/24 for k,d in coeff.items()))
    e2=(near*cosh(exact(radius)*delta))**2*(y0**3/3+y0*delta**2)*energy_weight(y0)*maximum_weight(I(0))
    l1=near*y0**2*l1_weight(y0)/2
    pp=shifted_primitive(n);pp0=real_primitive(n)
    while n<256*BASE:
        step=1<<max(0,n.bit_length()-1-mesh)
        nxt=min(n+step,256*BASE)
        nn=shifted_primitive(nxt);nn0=real_primitive(nxt)
        a=(nn-pp).b;b=(nn0-pp0).b
        assert a>=0 and b>=0
        x=dy*nxt
        e2+=(maximum_weight(dy*n)*a*energy_weight(x)/((dy*n)**2+delta**2)**3).b
        l1+=(iv.sqrt(dy*(nxt-n)*b)*l1_weight(x)/(dy*n)**3).b
        n=nxt;pp=nn;pp0=nn0
    Y=dy*n
    dsum=exact(sum(abs(c) for c in coeff.values()))
    osc=sum(exact(abs(c))*cosh(k*delta/2) for k,c in coeff.items())
    power=I('2.5')-lam/2-1/lam
    # For r=1/Y on [Y,2Y], K(ry)<=K(2)<=2: use 1-cos v <= v^2/2.
    tail=(osc*iv.exp(lam*(1-I('.57721566'))/2+1/lam+2/(lam*B*Y))
          *I(2)**(1/lam)*Y**(-power)/(iv.sqrt(I(5))*(1-I(2)**(-power)))).b
    tail=(iv.sqrt(maximum_weight(Y))*tail).b
    l1+=(dsum*iv.exp(ac+8/(iv.pi*B*Y))*B**kap*Y**(kap-2)/(2-kap)).b
    E=shifted_euler(q,exact(max(r for r,_ in previous.SCALES))/B)
    print('shifted finite spectrum',iv.sqrt(e2).b,'tail',tail,'Euler exponent',E,'empty L1',l1.b,flush=True)
    return (iv.exp(E/2)*(iv.sqrt(e2)+tail)).b,l1.b

def certify(table,den,ib,q,mesh):
    rad,_=rational_spectrum(table)
    ep=F(2,den)
    H=2*rad*ep
    rho=H*ib
    assert max(r for r,c in previous.SCALES)*ep*ib < rho < 1
    a=geometric(rho,exact(q),ib,H)
    spectrum,ab=spectra(table,den,ib,exact(q),mesh)
    lam,e,B=map(exact,(LAM,ep,ib))
    core=(iv.exp((lam/2+1/lam)*I('.577216'))*(e*B)**(I('1.5')-lam/2-1/lam)*
          iv.sqrt(a)*spectrum/(4*iv.sqrt(iv.pi))).b
    q1,q2=I('2.4'),I('3.3')
    exc=(e*ab/(4*iv.pi)*(
         2*B*iv.exp(2*previous.eu(q1)-q1*(I('.5')-exact(H)/2)*B)+
         2*iv.exp(2*previous.eu(q2)-q2*(B-1)))).b
    out=(I('3.440568')*(core+exc)/2).b
    print('inverse gap',den,'inverse small cutoff',ib,'q',q,'radius',rad,'mesh',mesh,flush=True)
    print('regular',core,'empty',exc,'classical relative upper',(2*(core+exc)).b,'switched relative upper',out,flush=True)
    print('positive lower count certified' if out<1 else 'no positive lower count certified')
    return out

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table',type=Path)
    parser.add_argument('gap',type=int)
    parser.add_argument('inverse_b',type=F)
    parser.add_argument('--q',type=F,default=F(3,5))
    parser.add_argument('--mesh',type=int,default=10)
    args=parser.parse_args()
    certify(args.table,args.gap,args.inverse_b,args.q,args.mesh)
