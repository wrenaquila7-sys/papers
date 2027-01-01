"""Regressions for the fine-scale argument in main.tex. No dependence on data files."""
from fractions import Fraction as Fr
from itertools import product,combinations
from math import pi,cos,sin,exp,sqrt,prod,log
from cmath import exp as cexp
import random
rng=random.Random(161631)
def transform(v,sgn=1):
    return [sum(y*cexp(sgn*2j*pi*i*k/len(v)) for i,y in enumerate(v)) for k in range(len(v))]
def ratio(z,kind,threshold):
    p=z.real if kind=='real' else 1j*z.imag
    return p*z.conjugate()/max(abs(z),threshold)**2
def off(z,th):return min(1.,max(0.,2-abs(z)/th))
def g(k,r):return k if 2*k<=r else k-r
def cond(c):return [(x+c[-1-j])/2 for j,x in enumerate(c)]
def mul(a):return prod(a,start=1.+0j)
def atoleq(a,b,t=2.e-10):assert abs(a-b)<t, (a,b)
def laws(n,r):
    laws=[]
    for i in range(n):
        a=rng.choice([[1]+[0]*(r-1)+[1], [1]*(r+1), [rng.randrange(1,8) for _ in range(r+1)], [1]*r+[0], [int(j in (0,1,r-1,r)) for j in range(r+1)]])
        laws.append([q/sum(a) for q in a])
    return laws
cnt=[0]*3
tw=0
for it in range(70):
    n=rng.randrange(3,7);r=rng.randrange(4,24);th=rng.choice([.025,.11,.2])
    a=laws(n,r);mu=[sum(p*j/r for j,p in enumerate(row)) for row in a]
    co=[sum(p*min(j/r,1-j/r) for j,p in enumerate(row)) for row in a]
    c=co.index(max(co));ordinary=[i for i in range(n) if i!=c]
    v=[0]+[j/r-.5 for j in range(1,r)]
    F=[x/r for x in transform(v)]
    G=[0j]*r
    for k in range(r):
        ch=[cexp(2j*pi*x*k/r) for x in range(r+1)]
        z=[sum(p*w for p,w in zip(row,ch)) for row in a]
        A=[sum(p*w*(x/r-mu[i]) for x,(p,w) in enumerate(zip(row,ch))) for i,row in enumerate(a)]
        if k and 2*k!=r:atoleq(F[k],-1j*cos(pi*k/r)/(2*r*sin(pi*k/r)))
        h={i:off(z[i],th) for i in ordinary}
        csum=0j; total=0
        for t in product([False,True],repeat=n-1):
            E=[i for i,b in zip(ordinary,t) if b]
            prob=prod(h[i] if b else (1-h[i]) for i,b in zip(ordinary,t))
            if prob<=0:continue
            total+=prob
            cnt[min(len(E),2)]+=1
            b=prod(ratio(z[i],'real',th) for i in ordinary if i not in E)
            if not E:
                u=b
                m=A[c]*mul(z[i] for i in ordinary)
                target=1j*A[c].imag*mul(z[i].real for i in ordinary)
            elif len(E)==1:
                i=E[0];l=1-off(A[i],th)
                u=b*l*ratio(A[i],'imag',th)
                m=A[i]*mul(z[j] for j in range(n) if j!=i)
                target=1j*l*A[i].imag*mul(z[j].real for j in range(n) if j!=i)
                if 0<l<1:tw+=1
            else:
                u=m=target=0j
            atoleq((F[k].conjugate()*(u*m-target)).real,0.)
            assert abs(u)<=1+1.e-12
            csum+=prob*u
        atoleq(total,1)
        G[k]=F[k]*csum.conjugate()
    assert max(abs(q.imag) for q in transform(G,-1))<1.e-9
    assert sum(abs(q)**2 for q in G)<=sum(abs(q)**2 for q in F)+1.e-12
    q=transform(G,-1)
    # Difference identity behind the short-interval test, including Nyquist edges
    atoleq(sum(abs(G[k]-G[k-1])**2 for k in range(r)),sum(abs((1-cexp(2j*pi*x/r))*q[x])**2/r for x in range(r)))
    atoleq(sum(abs(x)**2 for x in G),sum(abs(y)**2 for y in q)/r)
assert min(cnt)>0 and tw>0
print('FLOAT all multiplier cases in 70 product systems, no/one/many small factors:',*cnt,'partial derivative cutoffs:',tw)
print('FLOAT Fourier sign, sawtooth coefficient, realness, Gram contraction, cyclic difference cost checked')
for m in range(1,160):
    u=Fr(1,m)
    for d in range(1,10):
        a=1<<d;L=a//2+1
        # Squared Fejer coefficients by convolution have support 2(L-1)
        assert 2*(L-1)<=a
        assert 2*(L-1)+2*a<8*a
        assert (1+Fr(1,m))**m>=2
print('EXACT sampled band edges and no aliasing constants')
for t in range(200):
    l=8
    # Dyadic profiles T_j on intervals [2^j,2^(j+1)).
    d=[Fr(rng.randrange(100),10) for _ in range(l)]
    q=[sum(d[i]*2**i for i in range(j+1)) for j in range(l)]
    assert sum(x*x/2**(j+1) for j,x in enumerate(q))<=6*sum(x*x*2**i for i,x in enumerate(d))
    assert sum(d[i]*d[j]*2**min(i,j) for i in range(l) for j in range(l))<=6*sum(x*x*2**i for i,x in enumerate(d))
print('EXACT 200 dyadic kernel and cutoff energy arrays')
for T in range(12,62):
    # flip interval with positive sign of larger input, edges in hundredths of the smoothing scale
    for x in [Fr(1,T),Fr(1,2),Fr(1),Fr(5),Fr(20),Fr(49)]:
        for dx in [2,3,6,8]:
            y=x+dx
            for q in (-1,0,1):
                left=y-x+q
                assert 1<=left<=9 and left+min(2*x,1)<=10
                assert left+min(2*x,1)<=y+x+q
print('EXACT ramp inclusion, both very short and long flips')
