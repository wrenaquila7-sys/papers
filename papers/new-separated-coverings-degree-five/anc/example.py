"""Arb check of the obstruction to enlarging the short-edge certificate for table.dat."""
from flint import arb as A,ctx
from pathlib import Path
ctx.prec=160
pi=A.pi()
db=5*A(5).sqrt()*pi/24
mu=db*(A(5)/12+25/(4*pi)*(1-2/A(3).sqrt()))
raw=[list(map(int,r.split())) for r in Path('table.dat').read_text().splitlines()]
def weights(T):
    for p,q in zip(raw,raw[1:]):
        if p[0]<10000*T<q[0]:
            h=(10000*T-p[0])/(q[0]-p[0])
            return [(x+(y-x)*h)/1000000 for x,y in zip(p[1:],q[1:])]
    raise ValueError
def check(s,delta):
    u=(3*delta*(3-2*s)).sqrt()-3*delta
    x=s+u
    z=3-3*delta-2*x
    assert 0<s<x<z
    D=(x*x-u*u)*z
    ts=[];charge=0
    a=[x,x,z];c=[A(0),A(0),-u]
    for i in range(3):
        j=(i+1)%3;k=(i+2)%3
        for sig in [1,-1]:
            T=(a[j]+a[k])/2+sig*c[i]
            P=a[i]*(a[j]+a[k])-a[j]*a[k]+c[i]*c[i]-c[j]*c[j]-c[k]*c[k]+2*sig*(a[i]*c[i]-c[j]*c[k])
            t=pi/2-(P/(8*D*T).sqrt()).atan()
            ts.append(t)
            w=weights(T)
            if i==2 and sig==1:
                assert A('.75')<T<A('.775')
                charge+=w[6]*(t-pi/3)
            else:
                assert 1<T<A('1.1')
                q=t-2*pi/5
                if i<2:
                    assert 0<q<A('.028')
                else:
                    assert q<A('-.112')
                charge+=w[4]*q+w[5]*(-A('.112') if i==2 else q)
    Y=(A(27).sqrt()/4*(sum(ts)-2*pi)-db*D.sqrt())/mu
    print('s',s,'delta',delta,'T cross',(x+z)/2,'T opposite',s+2*u,'score',Y+charge)
    assert Y+charge<0
check(A('.764'),A('.00772'))
