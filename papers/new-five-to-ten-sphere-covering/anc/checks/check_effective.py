"""Exact and FLOAT tests for the large dimension comparison. Assertions must be enabled."""
import sympy as sp
from fractions import Fraction as F
from math import factorial
import itertools
if not __debug__: raise RuntimeError('enable assertions')
def zero(expr):
    assert sp.cancel(expr)==0,sp.factor(expr)

def algebra():
    n,K,a,d,y,u,z,S,X,b,m=sp.symbols('n K a d y u z S X b m', positive=True)
    Q=n*K
    zero((a-(1-a)*u**2/(Q-u**2))-(a*Q-u**2)/(Q-u**2))
    # kth derivative bound of the fraction (2u*y+y^2)/(N^2-u^2).
    # after multiplication by K^k write terms as abs sums on u/K<=11,
    # (N^2-u^2)/(nK)>=1/2, |u|/n <=.51, K/n<=.5, K>=.1
    # for K<2 instead n>=10^12 in terms containing u/n or K/n
    f=(2*u*y+y*y)/(Q-u*u)
    v,w=sp.symbols('v w')
    Q0=sp.symbols('Q0')
    for j in range(4):
        deriv=sp.diff(f.subs(n,Q0/K),u,j)
        expr=sp.cancel((K**j*deriv).subs(Q0,Q0+u**2))
        bounds=[]
        for large in [True,False]:
            vals=[0,0,0]
            for term in sp.Add.make_args(sp.expand(expr)):
                p=term.as_powers_dict()
                e=int(p[y]); g=-int(p[Q0]);k=int(p[K]);i=int(p[u])
                assert k+i<=2*g-1
                # n |term| <= coeff * 2^g * (K/n)^(g-1) * K^(k+i-2g+1) * (u/K)^i
                q=abs(term.as_coeff_Mul()[0])*2**g
                q*=F(1,2)**(g-1)*F(2)**(k+i-2*g+1) if large else F(2,10**12)**(g-1)*F(1,10)**(k+i-2*g+1)*11**i
                vals[e]+=q
            bounds.append(max(vals))
            assert max(vals)<=(10**5 if j==3 else 200 if large else 2000)
        print('x derivative',j,bounds)
    zero(((n*K*a**2)/(a+d*y/n))-(n**2*K*a**2/(n*a+d*y)))
    t=sp.Symbol('t')
    for c in [F(1,5),F(7,10)]:
        B=(c+(1-c)*F(1,10))*t-c-(t-1)/(t+1)
        if c==F(1,5):
            zero(B*25*(t+1)-(7*t**2-23*t+20))
            assert sp.discriminant(sp.cancel((B-(1+t)/1000)*(t+1)),t)<0
        else:
            assert B.subs(t,1)==F(3,100) and sp.diff(B,t).subs(t,1)>F(1,5)
    # exact normal at -1.278 using Taylor upper
    e=F(1278,1000)**2/2
    up=sum(e**i/factorial(i) for i in range(10))+e**10/factorial(10)/(1-e/11)
    assert F(15,100)**2*up**2*2*F(22,7)<1
    assert F(142,100)**2/10>F(201,1000)
    # Leave-one-out shift for both terms
    W,V,M,r,Y=sp.symbols('W V M r Y')
    p=sp.Symbol('p')
    delta=N=sp.Symbol('N')
    for j in [0,1,2,3,4]:
        expr=sp.diff((W+Y)**j,Y)
        zero(expr-(j*(W+Y)**(j-1) if j else 0))
    print('PASS angular derivatives, lower endpoint, polynomial controls')
def discrete():
    # (17) exactly for a finite law with the same conditional dependence.
    # w_i in {0,1,2}, density base_i exp(-linear field), with rational tilt.
    n=4
    B=[[0,1,1,2],[1,0,-1,1],[1,-1,0,2],[2,1,2,0]]
    vals=list(itertools.product(range(3),repeat=n))
    a=F(1,2)
    def F0(k,j):
        return sum(a**(k*t+t*t)*t**j for t in range(3))/sum(a**(k*t+t*t) for t in range(3))
    T=lambda w,j:(sum(t**j for t in w)-4*F0(1,j))/2
    for j,l in itertools.product([1,2],repeat=2):
        err=control=0
        for w in vals:
            prob=a**(sum(t*t for t in w)+sum(B[i][k]*w[i]*w[k] for i,k in itertools.combinations(range(n),2)))
            fields=[sum(B[i][k]*w[k] for k in range(n)) for i in range(n)]
            c=F(5,7)
            R=sum(F0(k,j)-F0(1,j) for k in fields)/2-c*T(w,1)
            cov=sum(F0(k,j+l)-F0(k,j)*F0(k,l) for k in fields)/n
            val=(T(w,j)-c*T(w,1))*T(w,l)-R*T(w,l)
            err+=prob*(val-cov); control+=prob*(val+cov)
        assert err==0 and control>0
        print('PASS conditional identity',j,l,'flipped sign detected')
def powers():
    N=10**8; B=3000
    assert N*F(1,32)*2048-40*2048*B>60*N
    assert (N*F(1,32)-2*B)*2048>61*N
    assert 60>32*F(3,2) and 60>16*2 and 60>4*6
    assert 610*B-N//2<=-48000000
    # quadratic min gain
    assert 2*2500+12100+2*1500<21000
    assert 21020<23000-10-241 and 23000+20<24000
    assert 1700+50<3000
    assert 40+5+3<51
    assert (51+1)*2+10<120 and 85+55+10<170
    # A opposed to curvature comparison from (2)
    assert 2*181+1+870+3<1300 and 1300+2*234+11<2500
    assert 2*250+2*181+1<865
    assert F(1,2)*3000+241<2000
    # deliberately lower n exponent until Markov no longer works
    assert F(2048,32)*10**7-40*2048*B<60*10**7
    print('PASS exponent budget and truncated dimensional bound control')
def numerical():
    import numpy as np
    from scipy.special import ndtr,erfcx
    from numpy.polynomial.legendre import leggauss
    # independent product quadrature on a nonregular Gram law in n=3
    for K in [.55,1.4]:
        n=3;a=(K-1)/(n-1);d=1-a;alpha=n*a/K
        D=np.array([[0,.05,-.027],[.05,0,.012],[-.027,.012,0]])
        G=d*np.eye(3)+a+D
        assert np.linalg.eigvalsh(G).min()>.15
        xs,vs=leggauss(50)
        w=np.stack(np.meshgrid(*([5*(1+xs)]*3),indexing='ij'),axis=-1).reshape(-1,3)
        prob=np.einsum('i,j,k->ijk',vs,vs,vs).ravel()*np.exp(-.5*np.sum(w*(w@G),axis=1)/K);prob/=prob.sum()
        t=w@(G-np.eye(n))/K
        def mom(t):
            out=[np.ones_like(t),np.sqrt(2*K/np.pi)/erfcx(t*np.sqrt(K/2))-K*t]
            for i in range(2,5):out.append(K*((i-1)*out[i-2]-t*out[-1]))
            return out
        from scipy.optimize import brentq
        m=brentq(lambda m:mom(alpha*m)[1]-m,0,2)
        m0=mom(alpha*m)
        F=mom(t)
        T=[(np.sum(w**j,axis=1)-n*m0[j])/np.sqrt(n) for j in range(3)]
        for j,l in itertools.product((1,2),repeat=2):
            c=alpha*(m0[j]*m0[1]-m0[j+1])
            R=np.sum(F[j]-m0[j],axis=1)/np.sqrt(n)-c*T[1]
            left=(T[j]-c*T[1])*T[l]
            cv=np.mean(F[j+l]-F[j]*F[l],axis=1)
            err=abs(prob@(left-R*T[l]-cv))
            control=abs(prob@(left-R*T[l]+cv))
            assert err<1.e-7 and control>.01
            print('FLOAT quadrature',K,j,l,'error %.3g control %.4g'%(err,control))
if __name__=='__main__':
    algebra();discrete();powers();numerical()
