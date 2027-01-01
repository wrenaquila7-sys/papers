"""Sum the integer enclosures and check the complete volumes."""
from fractions import Fraction as F
from math import comb, factorial as fac
from pathlib import Path
from sys import argv
import re

def lower(code):
    # Elementary lower bound, independent of the cubature.
    places = ((F('.28'),0,748),(F('.30'),1496,-388),(F(1,3),0,0),
              (F('.365'),5271,-2470),(F('.37'),6023,1378),(F('.39'),11197,-475),
              (F('.40'),10721,225),(F('.45'),11844,43),(F('.50'),0,0))
    if code==180:
        places=((F('.37'),6100,1300),(F('.40'),10000,350),
                (F('.45'),11750,150),(F('.50'),0,0))
    r = 0
    for (l,v,w),(u,_,_) in zip(places,places[1:]):
        a,b=F(v,10000),F(w,100)
        assert a>=0 and a+b*(u-l)>=0
        step=(u-l)/200
        for i in range(200):
            t = l+i*step
            r += (a+b*(t-l+step/2))*step/((t+step)*(1-t-step))
    return r

def display(f):
    y=-(-f*10**14//1)
    return f"{y//10**14}.{y%10**14:014d}"

def check(code,labels):
    assert __debug__ and code in (836,180)
    checked=set()
    s=F(1,9)-F(code,720000)
    assert F(10,91)<=s<F(1,9)
    found={}
    for label in labels:
        row=None
        for line in Path(label).read_text().splitlines():
            if line.startswith('k '):
                a,b,c=[int(i) for i in re.fullmatch(r"k (\d) code (\d+)/360000 projected (\d) nodes \d+ walls \d+ marks \d+",line).groups()]
                assert row is None and b==code
                row=(a,c)
            if line.startswith('VOL '):
                k,t,lo,hi=map(int,line.split()[1:])
                assert row==(k,t) and (t or k) not in checked
                exact=(1-(t or k)*s)**(k-1)/fac(k-1 if t else k)
                assert 0<lo<=exact*2**68<=hi
                assert (hi-lo)*10**7<lo
                checked.add(t or k)
            if line.startswith('UP '):
                k,p,v,m,d=[int(i) for i in re.fullmatch(r"UP (\d) (\d) (\d+) \* (\d+) / \(2\^100 \* (\d+)\)",line).groups()]
                assert (k,p)==row and (p==0 and 2<=k<=6 or k==5 and 7<=p<=8)
                assert m==8**k and d==fac(k-1) and v>0 and (p or k) not in found
                found[p or k]=F(v*m,2**100*d)
                row=None
        assert row is None
    assert set(found)==checked==set(range(2,9))
    bound=[1]
    for i in range(1,5):
        bound.append(100+sum(comb(i+1,j)*bound[j] for j in range(i)))
    found[9]=sum(comb(9,j)*v for j,v in enumerate(bound))*(1-9*s)**8/(fac(8)*fac(9)*s**9)
    for i in sorted(found):print(i,display(found[i]))
    r=lower(code)
    assert (F('.567') if code==180 else F('.609'))<r<=found[2]
    print("pair lower >",int(10**8*r),"/10^8")
    cost=sum(found.values())
    print("s",s,"total",display(cost),"exact",cost)
    print("gain >=",(1-cost)*10**10//1,"/10^10")
    err=F(1,2**52)
    assert bound==[1,101,404,2929,33936]
    assert (4+2**48)*bound[-1]<2**66 and 8*2**9*10**9*2**66*F(1,2**160)<err
    if code==836:
        assert s==F(2199,20000) and cost<=F('.99981679323235') and r>F('.60989618')
        eta,gamma=F('.000177'),F('1.21')
    else:
        assert s==F(3991,36000) and cost<=F('.99981420273388') and r>F('.56780726')
        eta,gamma=F('.000185'),F('1.13')
    assert cost+err<1-eta and 1+2*r-cost-err>gamma
    assert gamma*eta>F(1,4800)>F(1,4990)
    print("Volumes, cost and rational margins passed.")
    return cost
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    check(int(argv[1]),argv[2:])
