"""Exact tail and grid checks for res80.cpp. No external libraries."""
from fractions import Fraction as F
from math import factorial,comb
tau=F(1,30)
assert F(8,5)**30/factorial(30)<F(1,10**25)
assert 2*F(1,20)**13/factorial(13)<F(1,10**25)
assert F(3392780147,93960)*(1+2**28)*F(1,35)**27<F(4,10**27)
def M(m,j):
    if j>=2:return (j-1)*M(m-2,j-2)*F(11,10)
    if j:return F(11,10)
    return F(2)*F(11,10)**(m//2)
# upper bounds for the series and derivative sums at radius argument x
def totals(x):
    from functools import cache
    @cache
    def V(m,j):
        w=[M(m,j),(1+m*tau)*M(m+2,j+1)]
        for i in range(240):
            w.append(w[-2]*(1+abs(m-j+i-1)*tau)*(j+i+1)/((i+1)*(i+2)))
        for k in (0,1):
            z=[v*x**(l-k)*(l if k else 1) for l,v in enumerate(w) if l>=k]
            # tail beyond each of last two terms, ratio including derivative < 7/10.
            assert (tau+(1+25*tau)/240)*(1+26*F(1,240))*(1+F(2,240))*x*x < F(7,10)
            yield sum(z)+3*(z[-1]+z[-2])
    return {(m,j):tuple(V(m,j)) for m in range(26) for j in range(m+1)}
def env(T,U,cn):
    x=T*U
    V=totals(x)
    vals=[]
    for i in range(25):
        for y,z in [(0,0),(1,0),(0,1)]:
            s=0
            for j in range(i+1):
                s+=comb(i,j)*T**(i-j)*(tau*F(26,10))**j*max(V[i+y+z,j+y])*F(26,10)**(y+z)
            vals.append(s)
    # g,g' majorized by (1-tau x^2)^(-16), its derivative
    g=(1-tau*x*x)**-16
    gp=g*(32*tau*x)/(1-tau*x*x)
    mx=max(vals+[g,gp])
    # at most 4 such sums per coefficient (T factor in S when i=24 also covered by S^25, via Z & Y)
    return mx*cn*(10+2*T)
C=env(F(6,5),F(24,10),12*2**24)
assert C*50<10**24
print('complex incl derivatives',float(50*C))
A=env(F(17,10),F(211,100),12)
tail=A*181**2*F(10,17)**181
print('real truncation',float(tail),'real envelope',float(A))
assert tail<F(1,10**12)
B=env(F(6,5),F(211,100),12)
print('Stirling error',float(50*B*F(8,10**27)))
assert 50*B*F(8,10**27)<F(1,10**12)
m=128
assert 2*10**24*F(1,2**m)<F(1,10**13)
p=1/(1-F(22,7)**2/32)
assert p**2<F(21,10)
print('amplification',float(p*p))
assert not 1/(1-F(22,7)**2/18)**2<F(21,10) # thinner grid fails

# Power tails in core.h and price3.cpp
from functools import cache
@cache
def remainder(i,j,x,n,der):
    # upper after term n; multiplying each value by l^der/x^der for possible derivatives
    w=[M(i,j),(1+abs(i)*tau)*M(i+2,j+1)]
    for l in range(n+1):
        w.append(w[-2]*(1+abs(i-j+l-1)*tau)*(j+l+1)/((l+1)*(l+2)))
    ratio=(tau+(1+25*tau)/n)*(1+F(26,n))*(1+F(2,n))**der*x*x
    assert ratio<F(7,10)
    return 4*sum(w[l]*x**(l-der)*l**der for l in [n+1,n+2])
# g bounded by M_{2,0} majorant on even coefficients
small=max(remainder(i,j,F(222,100),124,0) for i in range(3) for j in range(i+1))
assert small<F(1,10**11)
assert max(remainder(i,0,F(222,100),124,1) for i in range(3))<F(1,10**14)
# dm: q_0 difference has the stated Stirling bound after division by t.
assert F(174611,125400)*(1+2**20)*F(1,30)**18<F(1,10**18)
# all coefficients (a_m-a_1)/t are bounded by 200(l+1) times m=25,j=0 majorant, from (14).
assert 800*remainder(25,0,F(222,100),124,1)<F(1,10**15)
def bigerr(d,k=214):
    return max(sum(comb(i,j)*(F(26,10)*tau)**j *F(26,10)**y*remainder(i+y+z,j+y,F(13,4),k,d)
               for j in range(i+1)) for i in range(25) for y,z in ((0,0),(1,0),(0,1)))
a,b,c=map(bigerr,[0,1,2])
Ab=85*c+60*b
Bb=60*b+15*a
print("tails for moments",float(small),"and divided differences",float(Ab),float(Bb))
assert max(Ab,Bb,27*a)<F(1,10**6)
assert 400*a < F(1,10**6)
assert bigerr(2,192)*85>F(1,10**6)
assert F(3392780147,93960)*(1+2**28)*F(1,30)**26<F(1,10**18)
print('PASS')
