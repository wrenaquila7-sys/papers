"""Directed checks for the uniform estimates in Table 2."""
from cert import *
assert __debug__
ctx.prec=100
ln2=A(2).log()
e=A.const_e()
def F0(q): return L(q)-2+2*ln2
def D(q): return F0(q)+(1-ln2)*q
def Fp(q): return (q/(q-1)).log()-2/q
def det(q): return (q*q/(4*(q-1))).log()
def eps(n,q):
    v=n-1
    t=q/2
    kp=4*(q-1)/(q-2)
    B=(-A(2)).exp()*(2*n*kp/A.pi()).sqrt()/(v*(t-2)-2)
    return R("1.4411")*e/2*v**(1/A(6))*(1/(12*v)).exp()*(1+R("1.855")*v**(-2/A(3)))**(-v+2*n/t)*B**(1/t)*(-n/t*D(t)).exp()
def check_constants():
    assert R('1.85575') < -A.airy_ai_zero(1)/A(2).root(3) < R('1.856')
    assert (2/A.pi()/A('3.71').sqrt()).sqrt()<R('.57491')
    assert R('.57491')*(2*A.pi()).sqrt()<R('1.4411')
    assert (A.pi()/2).sqrt()*(1/A(240)).exp()<R('1.26')
    # bound 1.4411*v^(1/6) exp(1/(12v)) (2/e)^v / s_c^v at v=19, decreasing
    v=A(19)
    assert R('1.4411')*v**(1/A(6))*(1/(12*v)).exp()*(2/e/(1+R('1.855')*v**(-2/A(3))))**v<R('.001')
    # signs and complex
    x=A('.0002')
    assert 2*(1-(1/A(2))**(5/A(3)))>R('1.36') and (1/A(2))**(2/A(3))<R('.63')
    assert R('.73')*x-2*R('.0068')*x**(5/A(6))>R('.0001')
    v0=R('.00083')
    assert x**(5/A(6))<v0 and v0*v0+4*R('.0068')*v0<R('.000024')
    assert R('.0001')/(1+8*A(2).sqrt()/R('.49'))**2>R('.00000017')
    # far powers
    assert 1-ln2-1/A(4)<R('.057')
    assert R('.057')*64<R('3.65') and R('3.65')*21/200<R('.39')
    assert R('.75')*(-R('.39')).exp()>R('.5')
    rate=(2*A(3).sqrt()*R('.05')*6/5).log()
    assert 5*rate+A(12).log()<R('-5.36') and rate<R('-1.57')
    assert (1-ln2)/2>R('.1534') and R('1.05').log()<R('.0488')
    assert R('0.1534')-(R('1.26')*A(20).sqrt()).log()/40-R('0.0488')/20-A(200).log()/200-A(40).log()/4000>R('.08')
    print('Constants pass, rate at 5',pr(rate))
def box(n0,a0,h0,b0,c0,E0,sub):
    n,b,c,Kerr=map(R,(n0,b0,c0,E0))
    a,t=R(a0),R(a0)/2
    assert D(t)/t>1/(6*(n-1)) and D(a)/a>1/(2*n)
    assert n*(Fp(a)+1-ln2)>(R('1.26')*n.sqrt()).log()
    Bmin=(-A(2)).exp()*(8*n/A.pi()).sqrt()/((n-1)*(A(h0)/2-2)-2)
    assert n*det(t)>-Bmin.log()
    if a0==80:
        assert n*det(t)>46 and 20*38/A(39)>19
        assert 2+A(19).log()-(160/A.pi()).log()/2<3
    E=eps(n,a)
    assert E<Kerr
    disp=(2-2*(1-R('.0001')).sqrt()).sqrt()
    delta=c*(b/(1+b*b).sqrt()-disp)**2-R('.000124')-2*Kerr
    assert delta>0
    print('box',n0,a0,h0,'eps',pr(E),'gap slack',pr(delta),end=' ',flush=True)
    if a0==80:
        print()
        return
    worst=A(0)
    C={}
    prod=A(1)
    for k in range(1,h0//2+1):
        prod*=1+8*(k-1)/(3*(n+R('.5')))
        if k<2: continue
        l=R(max(k,4))
        C[k]=(prod,F0(l),Fp(l),(l/(l-1)).log(),l)
    for j in range(a0*sub,h0*sub):
        a=R(j)/sub
        H=R(j+1)/sub
        K=j//(2*sub)
        outer=(2*n/((n-1)*a-2*n))*(R('1.26')*n.sqrt())**a*(-n*D(a)).exp()
        f=F0(a)
        u=Fp(a)
        v=A(1)
        total=b**a
        for k in range(1,1+j//sub):
            v*=(H+1-k)*b/k
            if k<2: continue
            if k<=K:
                P,L0,u0,m,l=C[k]
                gap=n*(f-L0-(a-l)*u0)-a*m/2
                assert gap>0 and n*(u-u0)>m/2
                Y=cap(1/gap.expm1()+outer,1)
                # both factors decreasing with q, on q>=a
                mk=cap(((k-1)/(a-1))**k*P+Y**(1-k/a),1)
                if k==K: last=mk
            else:
                mk=last**((a-k)/(a-K))
            total+=mk*v
        assert total<(1-c)*a/2*b*b,(n,a,total,(1-c)*a/2*b*b)
        worst=top(worst,total*2/(a*b*b))
    bound={6:'.335', 8:'.265', 10:'.227', 20:'.082', 40:'.044'}[a0]
    assert worst<R(bound)
    print('worst',pr(worst),'subdivisions per unit',sub)
def unbounded():
    b=R('.05')
    v=A(40)/3
    assert ((1+v)*(1+v).log()-v)/v+1+b.log()<R('-.1334')
    tail=(-R('13.34')).exp()/(1-(-R('.1334')).exp())
    assert tail<R('1.3e-5')
    print('C6 geometric',pr(tail))
    S,P=A(0),A(1)
    for k in range(2,100):
        P*=1+8*(k-1)/(3*R('20.5'))
        S+=P*((k-1)*b)**k/factorial(k)
    assert S<R('.00171') and (S+tail)*80/79<R('.0018')
    # interval upper by endpoint monotonicity, splitting positive and negative part
    worst=slope=R('-1000')
    D0=2/A(3)
    for i in range(2*500,60*500):
        x=A(i)/500
        y=A(i+1)/500
        u=(e*b*y).log()
        k=5*top(u,0)
        first=80/y*u.min(A(0))
        m=D0*(x-1-x.log())
        assert 20*m-D0*y>ln2
        t=k-(1-1/x)*m
        slope=top(slope,t)
        worst=top(worst,20*t+first+(1-1/y)*(D0*y+ln2))
    print('C6 terms<100',pr(S),'lambda worst slope',pr(worst),pr(slope))
    assert worst<-21 and slope<-R('.05')
    # x>=60, at n=20 after division by n
    assert 5*(3*e).log()-(1-1/A(60))*(D0*(59-A(60).log())-2-ln2/20)<-23
    assert 5/A(60)<(1-1/A(60))*D0*(1-1/A(60)-1/A(20))
    assert 100*(-A(21)).exp()<R('1e-7')
    assert -Fp(A(4))>R('.2123') and F0(A(80))+A(80).log()-(A(3)/4).log()>R('.66')
    assert R('.2123')+(R('.66')-A(80).log())/80>R('.158')
    assert 20*R('.158')-(A(4)/3).log()/2>3
    assert D(A(80))/80>R('.25')
    assert R('1.26')*A(20).sqrt()*(-A(5)).exp()<R('.039')
    assert 3*(R('1.05')*R('.039').sqrt())**80<R('1e-40')
    assert 2*(-A('5.36')*20).exp()/(1-(-R('1.57')).exp())+(-A(320)).exp()<R('1e-40')
    assert R('.0018')+R('1e-7')+R('2e-40')+2*R('.2')**40<R('.01')
def asymptotic():
    # Section 5.5. Check elementary comparisons at their respective endpoints.
    d=A(200000)
    n=d/2
    assert 4+50*(d.log()/d).root(3)<6
    assert A(25)**3/(2*324)>24 and 8*d**(-23)<R("1e-60")
    r=R(".97")
    assert (r/(1+(1-r*r).sqrt()))**2<2/A(3)
    assert 4*(ln2-1)-2*r.log()-F0(A(4))<-1/A(50)
    assert ln2-1-r.log()-Fp(A(4))<-1/A(20)
    assert (R("1.26")*n.sqrt()).log()+d.log()/4<n/400
    assert 5*(-n/200).exp()<1/A(12)
    delta=R("1e-60")
    radius=R("5e-21")
    assert 65*R("1e-20")<R(".05")*2
    assert (4*delta)**(3/A(4))<R("3e-45")
    assert 2*delta<(radius/2)**2 and radius**2/20>R("1e-42")
    assert delta/(1+8*A(2).sqrt()/R(".49"))**2>R("1e-76")
    print("ASYMPTOTIC PASS")


if __name__=='__main__':
    check_constants()
    for dat in [(250,6,8,'.2','.6','.0058'),(75,8,10,'.2','.6','.0066'),(50,10,20,'.2','.6','.0047'),(30,20,40,'.1','.6','.0013'),(20,40,80,'.1','.6','.0015'),(20,80,80,'.05','.9','.00048')]:
        box(*dat,50)
    unbounded()
    asymptotic()
    print('UNIFORM PASS')
