"""BJS v6 equations (18), (31), (40), (43)-(44); positive Arb operations."""
from pathlib import Path
from flint import arb as R, ctx
import json

ctx.prec = 192
ctx.threads = 1
one = R(1)
e = one.exp()
k = R("0.9607")
last = [(2,33),(3,39),(4,45),(5,51),(6,54),(7,57),(8,58),(10,61),
        (12,63),(13,64),(14,65),(18,66),(20,67),(26,68),(34,69),
        (46,70),(82,71),(345,72),(500,73)]
kap = [k, R("0.9557"), R("0.9457"), R("0.9261"), R("0.8914"), R("0.8349")]
kt = R("0.9214")
def tab(n):
    if n == 1:
        return one
    return next((R(c)/100 for end,c in last if n <= end), k)

def gamma(corrected):
    return [(R(j + int(corrected))/5).exp() for j in range(5)] + [4*e/3]

def geometric_ratio(n, eps, A):
    return A + (8*e/6 + 2*(2+eps)*k/3)*(k/A)**(n-2)

def calculate(eps, corrected=True, certified=None, tight=False):
    ga = gamma(corrected)
    growth = [v+(u+v)*eps for u,v in zip(ga,kap)]
    A = growth[0]
    at = kt + (5+4*eps)*eps
    assert all(x <= A for x in growth[1:]) and at < A and A < 1
    # Upper bounds for f_n/(2e^2 h), cf. equation (18).
    if certified is None:
        q = [None]+[tab(n)**(n-1) for n in range(1,502)]
    else:
        q = [None]+[R(num)/den if tight else (R(num)/den).max(tab(n)**(n-1))
                    for n,(num,den) in enumerate(certified,1)]
        q += [q[-1]*k**j for j in range(1,502-len(q)+1)]
        assert len(q) == 502
    t = [None,R(3)]
    tp = [None,R(3)]
    for n in range(2,502):
        common = 2*q[n]
        def branch(i):
            return growth[i]*t[-1] + 2*ga[i]*q[n-1] + common
        val = branch(5)
        if n%2:
            val = val.max(at*t[-1] + 6*(1+eps)*q[n-1]+2*(2+eps)*q[n])
        else:
            for i in range(5):
                val = val.max(branch(i))
        t.append(val)
        tp.append(A*tp[-1] + 8*e/3*q[n-1] + 2*(2+eps)*q[n])
    j1,j2 = [geometric_ratio(n,eps,A) for n in (499,502)]
    prefix_odd = sum(t[1:501:2], R(0))
    prefix_even = sum(t[2:501:2], R(0))
    def geom(v,j,init):
        return init + v*j/(1-j*j) if j < 1 else None
    lemma14 = [geom(tp[498],j1,sum(t[1:498:2],R(0))),geom(tp[501],j2,prefix_even)]
    # x_j majorises tau_(500+j); x_j=A*x_(j-1)+b*k^(j-1).
    # For the general table calculation Lemma 8 suffices beyond 500;
    # the optional verified q sequence contracts by k from index 60.
    q500 = k**499 if certified is None else q[500]
    b = (8*e/3+2*(2+eps)*k)*q500
    odd = (A*t[500]+b*(1+A*k)/(1-k*k))/(1-A*A)
    even = A*odd+b*k/(1-k*k)
    return A,j1,j2,lemma14,[prefix_odd+odd,prefix_even+even],t[2],(odd,even)

def out(x):
    return x.str(13) if x is not None else 'diverges'

if __name__ == "__main__":
    import sys
    verified=json.loads(Path(sys.argv[1]).read_text()) if len(sys.argv)>1 else None
    for name,eps in [('1/100',one/100),('1/200',one/200),('Johnston',R('0.00477')),
                     ('1/221',one/221),('B repair',R('0.0017')),('JS',R('0.0005543')),('BJS',R('1.452e-7'))]:
        print(name, '1/eps',out(1/eps))
        for label,g,v in [('printed gamma',False,None),('corrected gamma',True,None)]+(
                [('checked c_n',True,verified)] if verified else []):
            A,jo,je,l14,pair,t2,tail=calculate(eps,g,v)
            print(' ',label,'J499/J502',out(jo),out(je),'L14',*map(out,l14),
                  'direct',*map(out,pair),'tau2',out(t2),'tail',*map(out,tail))
    for n in (499,502):
        lo,hi=R(215),R(225)
        for _ in range(40):
            m=(lo+hi)/2
            ep=1/m
            ratio = geometric_ratio(n,ep,k+(gamma(True)[0]+k)*ep)
            if ratio < 1:
                lo=m
            else:
                assert ratio >= 1
                hi=m
        print('crossing J',n,lo.union(hi).str(13))
    print('fixed-k limit',out(k+8*e/6+4*k/3))

    if verified:
        A,jo,je,bound,pair,t2,tail=calculate(R('0.00477'),True,verified,tight=True)
        print('GRH direct measured q_n (no decimal Table 2 rounding)', *map(out,pair))
        assert pair[1] < 190
        assert calculate(R('0.0017'),True,verified)[4][1] < 152
        js = calculate(R('.0005543'),True,verified)[4]
        assert js[0] < R('137.386') and js[1] < R('140.797')
        chen = calculate(R('1.452e-7'),True,verified)[4]
        assert chen[0] < R('132.6') and chen[1] < R('136.1')
        for name,ep in [('1/100',one/100),('1/200',one/200),('Johnston',R('.00477')),('JS',R('.0005543'))]:
            *_,tot,t2,tail=calculate(ep,True)
            print('published inputs/partial sums n<=500',name,*[out(x-y) for x,y in zip(tot,tail)])
