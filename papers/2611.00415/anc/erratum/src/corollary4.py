"""BJS final inequality. Arb bounds with analytic endpoint majorants, independent of Chen's code."""
from flint import arb as R, acb, ctx
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'anc/audit'))
from independent_check import constants
ctx.prec=256
ctx.threads=1
E=R(1).exp()
G=R.const_euler().exp()
tp=constants()['twin_constant']
invU=G/(2*tp)
badU=1/(2*G*tp)
one=R(1)
eps=R('1.452e-7')
a=R('1e-5')
e0=R('1e-4')
cbar=acb.integral(lambda t,analytic: (2-3*t).log(analytic=analytic)/(t*(1-t)),one/8,one/3).real
assert cbar>R('.36308372') and cbar<R('.363084')

def epsprime(w,d,sharpen):
    K=w**d
    prod,last=1,None
    for p in range(3,200,2):
        if any(p%q==0 for q in range(3,isqrt(p)+1,2)): continue
        prod*=p
        if R(prod)>K:
            assert last and R(prod//p)<K  # all numerical tests strictly between primorials
            return p if sharpen else last
        last=p
    raise ValueError('primorial cutoff')

def exponents(t,d):
    # E=t(1-beta). Each E and its derivative in log(t) increase here.
    es=100*t**(1-d/2)/(d*t.log())**2
    ep=t/(R('40.904')*t.log())
    assert es*(1-d/2-2/t.log())>5 and ep*(1-1/t.log())>5
    return es,ep

def character_errors(L,d):
    w=L-5*L.log()
    es,ep=exponents(w,d)
    # The varying-exponent envelope also bounds the fixed base beta inner supremum.
    def pbound(ex):
        pv=11*w.log()*(R('3.2e-8')/w**6+w**2*(-ex).exp()/(1-ex/w))
        # t^(6.5)/(t-5log t)^10 = t^(-3.5) (1-5log(t)/t)^(-10).
        extra=27*(4*w**R('6.5')/(w-5*w.log())**10 + 4/w**R('3.5')
                  +18*w**R('1.5')*(-w/12).exp()+R('2.5')*w**R('7.5')*(-w/6).exp())
        p2=pv+extra+(-w/2).exp()/(2*R(2).log()*w**6)+R('.4')*w**5*(-w).exp()
        p1=p2+(R('.67')+2*(-w/6).exp())/w**8
        return p1*(1+1/(L**2*w**3)+1/((1-4/w)*L))+R('2.2')/L**2
    p=pbound(es.min(ep))
    ps=pbound(ep)
    c1=R('3.2e-8')/w**6+w**2*((-ep).exp()/(1-ep/w)+w**10*(
            R('1.02')*(-w/2).exp()+3*(-2*w/3).exp())+R('9.4')*w**R('1.515')*(-R('.8274')*w.sqrt()).exp())
    c2=c1*(1+1/(L**2*w**3)+1/((1-4/w)*L))+1/L**2+R('1.3841')*L**4*(-L).exp()/L.log()
    u=L.log()
    r=u.log()
    qlog=(10*w.log()).log()
    cm=(R('1.5')/L+(L+10*u)/(L-10*u))*(L/w)**d*(G*(1+d.log()/r)+R('2.5')/((d*w.log()).log()*r))
    cm+=R('1.3841')*L**(2+d)*(-L).exp()/(u*r)
    a1=c2*R('13.841')*u/(L**(2-d)*r*qlog)+cm
    aval=a1*r/(tp*L**d)*(G*(R(10).log()+r)+R('2.5')/qlog)
    deletion=R('.9')*(-L/2).exp()*L**4/(w**10*u)
    assert p<1 and ps<1 and aval<R('1e-18') and deletion<R('1e-50')
    return p,ps,aval,deletion

def bilinear(L3,d):
    v=L3-15*L3.log()
    es,ep=exponents(v,d)
    ef=es.min(ep)
    nu=ef/v
    vp=R('3.2e-8')/v**4+v**4*((-ef).exp()/(1-nu)+v**10*(R('1.02')*(-v/2).exp()+3*(-2*v/3).exp()))
    v0=vp*(1+1/(L3**10*v**5)+1/((1-6/v)*L3))+3/L3
    m=39*v0+108*L3**16*(-L3).exp()/L3.log()+26*L3**5/v**10
    m+=88*L3**5*(2*(-L3).exp()+(-L3/2).exp())+106/L3**6
    return m

def f(s):
    return 2*G*(s-1).log()/s
def F(s):
    # Integral of log(t-1)/t from 2 to b = s-1.
    b=s-1
    integ=(b-1).log()*b.log()+(1-b).polylog(2)-R(-1).polylog(2)
    return 2*G*(1+integ)/s
def h(s):
    if s<=2: return (-R(2)).exp()
    if s<=3: return (-s).exp()
    return 3*(-s).exp()/s

def evaluate(label,t,d,original_x3=False,fix_u=True,fix_arg=True,fix_c=True,sharp=False,proof_bounds=False):
    L=R(t).exp(); d=R(d)
    L3=R('30.62').exp() if original_x3 else L/8
    w=L-5*L.log(); v=L3-15*L3.log()
    rhs=10**9*(1+R('9e-7')/R(10**9).log())
    gates=[a*L-10*w.log()-R('2.5')*L.log()-rhs,(R('.25')-a)*L-20*L.log(),
           1-8*a-160*L.log()/L,w**d-3022,10*R(3).log()+a*L-10*L.log()-rhs,
           w.log()-R('10.4'),v.log()-R('10.4'),R(1)/24-a,R(1)/6-a,
           w/2-10*w.log()-10*L.log(),10*L.log()-R(10**9).log()]
    assert all(x>0 for x in gates) and (not original_x3 or 8*L3<L)
    c1,c2=(R('132.6'),R('136.1')) if fix_c else (R(106),R(107))
    Uf=invU if fix_u else badU
    T=L3 if fix_arg else 8*L3
    p1,p2=epsprime(w,d,sharp),epsprime(T-15*T.log(),d,sharp)
    e1,e2=one/(p1-2),one/(p2-2)
    p,ps,ab,dt=character_errors(L,d)
    m=bilinear(L3,d)
    C,D=c1*eps*E**2,c2*eps*E**2
    eta=R('32.02')/L**2
    s=4-8*a
    r=s-160*L.log()/L
    # Drop the positive excess factor 1+eta multiplying the positive brace in (b).
    ma=(1-f(r)).max(F(r)-1)
    brace=f(r)-e1*(1-f(r))-(1+e1)*D*h(r)-(3*e1+ab)*(ma+D*h(r))-ab-R('64.04')/L**2
    assert brace>0 and f(s)-D*h(s)>0
    SA=8*(1-eta)*(f(s)-D*h(s))-invU*(p+dt)/L
    SB=8*brace-invU*(ps+dt)*R('13.841')*L.log()/((10*w.log()).log()*L)
    k=8*(one/6-a); rr=1/(1-(-L/8).exp())
    ll=(R(8)/3).log()+64/L**2
    l2=rr*(G/4*((R(6).log()+((3-8*a)/(3-18*a)).log())/(R('.5')-a)+512/(k*L**2))+ll*C*h(k))
    def sumq(pv,e1case):
        l1=(2*G/k+C*h(k))*(L**2*(-L).exp()*rr*ll*R('1.3841')/L.log()+pv/L**2)
        lv=pv*(1/L+R('.55'))+R('1.3841')*ll*(-L/2).exp()*L**3/(L.log()*w**10)
        # With proof_bounds, charge the remainder bound BJS (169) for the sets A_q, in units of N/log^2 N.
        # The comparison rows keep the formula of the earlier evaluations.
        aq_remainder=lv*Uf if proof_bounds else lv*Uf/L
        return R('8.0004')*(1+eta)*(1+e1case)*(l1+l2)+aq_remainder
    mainB=R('1.00005')*(1+e2)*(1+R('4.51')/L**2)*(2*G/(R('.5')-a)+3*C*h(R('1.5')-3*a))*(1+e0+9/L)
    mainB*=cbar+36/L**2+ll*(10*(1+e0).log()/L+27/L**2)
    remB=Uf*(320*m*(1+e0)/3+R('.13')*(1+e0)*L**5*(-L/8).exp())/(1+e0).log()
    if proof_bounds:
        # The half-open intervals in BJS (180) number at most j0+1.
        j0=5*L/(24*(1+e0).log())
        remB*=1+1/j0
    rest=3*L**2*(-L/8).exp()*invU
    ra=SA-(sumq(p,R(0))+mainB+remB)/2-rest
    rb=SB-(sumq(ps,e1)+mainB+remB)/2-rest
    print(label,'eps denominators',p1-2,p2-2,'m',m.str(14),'case a',ra.str(14),'case b',rb.str(14))
    # pi_2^* >= pi_2 - 1 - sqrt(N): sufficient for the two positive witnesses.
    if label.startswith('witness'):
        assert R('.0002')/invU > L**2*((-L).exp()+(-L/2).exp())
        assert ra>R('.124') and rb>R('.0002')
    return ra,rb

print('U inverse',invU.str(18),'old',badU.str(18),'ratio',(invU/badU).str(18),'cbar',cbar.str(18))
for label,uu,arg,cc in [('as printed',False,False,False),('i only',True,False,False),
                        ('ii only',False,True,False),('iii only',False,False,True),('all three',True,True,True)]:
    evaluate(label,'32.7','1.478',True,uu,arg,cc)
evaluate('unsharpened 32.7','32.7','1.4776')
r=evaluate('witness 32.72','32.72','1.4767',proof_bounds=True)
assert r[1]>R('.00031')
r=evaluate('witness 32.7 sharp','32.7','1.4776',sharp=True,proof_bounds=True)
assert r[1]>R('.00409')
evaluate('i and ii only','32.7','1.478',True,True,True,False)
evaluate('witness earlier 32.716','32.716','1.4768',proof_bounds=True)
