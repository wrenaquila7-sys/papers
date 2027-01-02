"""Negative controls. Failure of a certificate does not imply a counterexample."""
from extras import *
from checkR import eps
assert __debug__
ctx.prec=144
# Near-extremal algebra. Rank one, p=6/5, normalized functional on two atoms.
x=R('0.01')
p=6/A(5)
U=(1-x)**(1/p)*(1-x)**(1/A(6))
V=x**(1/p)*x**(1/A(6))
P,Q,xi=U**2,V**2,-U*V
assert (P+Q-2*xi).contains(1)
assert (Q-x-xi).contains(0) and not (Q+x-xi).contains(0)
absval=P+Q+2*xi
assert 1-4*x<absval<1-R('3.9')*x
K=P+Q
assert 1-2*x<K<1-R('1.9')*x
print('algebra: xi not Q+x, B(abs) and diagonal K',pr(xi),pr(absval),pr(K))
# Polarization can lower the oscillating form
assert val(8,A(8))[0]<0<val(8,A(11))[0]
print('two small positive masses, separation 11 folded to 8',pr(val(8,A(11))[0]),pr(val(8,A(8))[0]))
# A test at a rational point near a local maximum
r=A(7650090268534871)/562949953421312
f,v=val(12,r)
f1,v1=val(12,r+R('1e-16'))
assert f>0 and v<0 and f1>f
print('d=12 point near maximum has positive derivative',pr(-v),'future gain',pr(f1-f))
# first coefficient of Qu-Wong and Watson
aa=-A.airy_ai_zero(1)/A(2).root(3)
assert R('1.85575')<aa<R('1.856')
assert R('1.441')<2/R('3.71').root(4)<R('1.4411')
print('Airy coefficient refuses 1.856',pr(aa))
# Gram check: zonal degree-two harmonic standardized. U = omega_1^2.
for d in (8,39,499):
    moments=[(A(1)/2).rising(i)/(A(d)/2).rising(i) for i in range(5)]
    centered=lambda j:sum(comb(j,k)*(-A(1)/d)**(j-k)*moments[k] for k in range(j+1))
    _,C,T=diagram(d,2)
    v=centered(2)
    r3=centered(3)/v**(A(3)/2)/T[0][0]
    r4=centered(4)/v**2/C[0][0]
    assert r3<1 and r4<1
    if d==499:assert r3>R('.99') and r4>R('.99')
    print('zonal d, ratios',d,pr(r3),pr(r4))
# Uniform estimates
assert eps(A(20),A(80))>R('.00047')
# C1, k=2 core term alone (same upper-bound recipe), force 0.8 instead of 0.6
ratio=(1+8/(3*R('250.5')))/5
assert ratio>R('.2')
print('Refuse 0.00047 in C6 and 0.8 in C1',pr(eps(A(20),A(80))),pr(ratio))
# Real binomial truncation: removing the fractional-power term fails
q=R('6.5')
z=A(2)
assert (1+z)**q>sum(q.bin(k)*z**k for k in range(7))
# Check the example in Section 9 before conversion to decimal.
s,B,J,T=low(8)
obj=Checker(Sphere(8,F(1,s),J,B,T))
def check_example():
    q0, q1 = F(6), F(153, 25)
    a, h, c, b = R(q0), R(q1), F(65, 100), R(72)/100
    g = obj.gap(q0, q1)
    def cost(key):
        return ((2*g/a).exp()*top(obj.E(q0,key), obj.E(q1,key))).upper()
    neg, ec = cost("-"), cost(c)
    x = sign(a, neg)
    loss = top(4*x, (ec-R(c)+2*x)/(1-R(c)))
    left, xl = obj.M(q0)
    right, xr = obj.M(q1)
    exterior = cap(top(xl, xr)*g.exp(), 1)
    m = {k:cap(g.exp()*top(left[k],right[k])+exterior**(1-k/a),1) for k in left}
    value, beta = score(a, h, m, b)
    assert neg < R(".39812") and x < R(".004605") and ec < R(".69071")
    assert loss < R(".14261") and beta > R(".16465")
    assert value / (b*b) / (a/2) < R(".670")
    print("SECTION 9 EXAMPLE PASS")
check_example()

# Vary the multiplier and inflate the costs on a nearby interval.
for success,kw in [(True,{}),(False,dict(cs=[0])),(False,dict(factor='1.05')),(False,dict(mfactor='2'))]:
    ok,row=obj.point(600,610,**kw)
    assert ok==success
    print('critical',kw,ok,*row)
assert obj.S.integrals(F(7))[1]**2<obj.S.integrals(F(6))[0]*obj.S.integrals(F(8))[0]
print('strict chord test at 6,7,8 passes')
below=build(8)
for a,b,success in [(590,591,True),(585,586,False)]:
    ok,row=below.sub(F(a,100),F(b,100))
    assert ok==success
    print('threshold',ok,*row)
obj=big(499,2,285)
for l,r,success in [(600,650,True),(700,800,False)]:
    ok,row=obj.point(l,r)
    assert ok==success
    print('wide',ok,*row)
# Orthogonality alone cannot replace peak alignment.
u,v=val(8,A(1))
peak=u+(1-u*u-8*v*v).sqrt()
assert peak>1
print('orthogonal residual at unit radius, b=1, d=8',pr(peak))
print('CONTROLS PASS')
