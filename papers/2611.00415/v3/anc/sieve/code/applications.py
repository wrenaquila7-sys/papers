"""Uniform derivative comparison and the actual GRH rows. All real arithmetic in Arb."""
from fractions import Fraction
from flint import arb as B, ctx, fmpq
ctx.prec=192
ctx.threads=1
k=B(75)/74
c=2*B.const_euler().exp()
small=c*k*B(1).exp()
large=c*k*(5*k-2).exp()/3
assert 2<k.exp()<3 and small<27 and large<27
print("derivative constants, s<=3 then s>=3",small.str(20),large.str(20))
for name,e,old in [
        ("Theorem A",".0005543","113"),("B at A.5",".00477","154"),
        ("B revised",".0017","152"),("Johnston/GRH",".00477","190"),
        ("BJS/Chen","1.452e-7","106")]:
    e=B(e)
    print(name,"sufficient E", (27*e).str(15),"comparison coefficient",(e*B(old)).str(15))
    assert 27<B(old)
assert 27*B('.00477')<B('.73458') and 27*B('.0017')<B('.73458')
U=2*(-B.const_euler()).exp()*B('.6601618158')
def f(x): return c*(x-1).log()/x
for label,L,M,alpha,bb,xi in [
    ('Johnston 4.18',73,11,'.274','2.001',142),('v2 I7',73,11,'.273','2.001',142),
    ('v2 I8',200,10,'.2','2',None)]:
    L=B(L); a=B(alpha); b=B(bb); eps=B('.00477'); z=(L/M).exp()
    sc=M*(Fraction(1,2)-Fraction(alpha))
    s=B(fmpq(sc.numerator,sc.denominator))
    slack=a*L-(b+1)*L.log()-B(1155).log()
    logH=L/2-(b+1)*L.log()
    assert slack>0 and a*L>b+1 and logH>B(25).log() and z>694 and 2<s<=3
    V=1-xi/L**2 if xi else (1-B('1.002')*M/(z-1))*(1-M**2/(2*L**2))
    assert V>0
    shift=f(s/(1+eps))
    conservative=f(s)-27*eps*(2-s).exp()
    R=B('.081')/(U*L**(b-2))
    coeff=M*V*shift-R
    robust=M*V*conservative-R
    print(label,"support log slack",slack.str(15),"s",s.str(12),"shifted f",shift.str(16),
          "coefficient",coeff.str(17),"coefficient with 27",robust.str(17))
    assert coeff>robust and robust>(B(4) if xi is None else B('.146'))
    if xi is None: assert 4*U*L.exp()/L**2>1
s=B('3.87')
js_grh=f(s)-27*B('.01312')*3*(2-s).exp()/s
assert js_grh>B('.92')
print("JS GRH side remark, conditional on its outer product; lower sieve brace",js_grh.str(18))
