"""Validated P6 one-dimensional integrals, independent of dpl and cert2."""
from fractions import Fraction as Q
import json
from pathlib import Path
from flint import acb, ctx, fmpq

ROOT=Path(__file__).resolve().parent
ctx.prec=160
ctx.threads=1
def aq(q):
    q=Q(q)
    return acb(fmpq(q.numerator,q.denominator))
a=aq(Q(1,4))
# For r(u)=1/u on (1/4,1/2), R2(t)=log((t-a)/a)/t on [1/2,3/4].
# The cap 1/3 contributes zero R3-density at total 1 (one isolated triple).
R3half=acb.integral(lambda t,analytic: ((t-a)/a).log(analytic=analytic)/(t*(1-t)),aq(Q(1,2)),aq(Q(3,4)))/3
T0g=-6*R3half
Phi_g=2*R3half
# At sigma=alpha, the three-rough diagonal vanishes and |B_eff|=2 R2(3/4).
Balpha=aq(Q(8,3))*aq(2).log()
t=aq(Q(29,30)); cap=aq(Q(1,2))
R2t=(cap/(t-cap)).log()/t
R3t=acb.integral(lambda u,analytic: ((u-a)/a).log(analytic=analytic)/(u*(t-u)),aq(Q(1,2)),aq(Q(43,60)))/3
B1eta=-(2*R2t+6*R3t)
values=dict(R3_cap_half=R3half,T0g=T0g,Phi_g=Phi_g,Balpha=Balpha,B1_eta=B1eta)
def enclosure(v):
    assert v.is_finite() and v.imag.contains(0)
    return [str(v.real.lower().fmpq()),str(v.real.upper().fmpq())]
out={'precision_bits':ctx.prec,'threads':ctx.threads,
     'enclosures':{k:enclosure(v) for k,v in values.items()},
     'display':{k:str(v.real) for k,v in values.items()}}
# Independent global diagonal enclosure on t in [3/4,29/30].
# Put G(t)=2 R2(t)+6 R3(t), so B_eff_j(sigma)=(-1)^j G(1-sigma).
# For t>=3/4, R2=log((1/2)/(t-1/2))/t.
# R3=(1/3)*int_(1/2)^(t-1/4) p(u)/(t-u) du,
# p(u)=log((u-1/4)/(1/4))/u. On [1/2,3/4], 0<=p<=4/3 and 0<=p'<=8.
# Thus |R3''| <= (32+64/3+16)/3=208/9, while
# |R2''| <= 64/3+128/9+128/27=1088/27 (using log 2 < 1).
# Hence |G''| <= 5920/27 < 224, including the right limit at t=3/4.
N=512
step=(Q(29,30)-Q(3,4))/N
slack=Q(224,8)*step**2
grid=[]
for n in range(N+1):
    tq=Q(3,4)+n*step
    tv=aq(tq)
    r2=(cap/(tv-cap)).log()/tv
    r3=acb.integral(lambda u,analytic: ((u-a)/a).log(analytic=analytic)/(u*(tv-u)),aq(Q(1,2)),aq(tq-Q(1,4)))/3
    grid.append(tuple(map(Q,enclosure(2*r2+6*r3))))
global_lo=min(x[0] for x in grid)-slack
global_hi=max(x[1] for x in grid)+slack
assert global_lo>=Q('0.8704') and global_hi<=Q('1.8485')
out['global_diagonal']={
    'grid_subintervals':N,'t_interval':['3/4','29/30'],
    'second_derivative_bound':'224','chord_slack':str(slack),
    'G_interval':[str(global_lo),str(global_hi)],
    'G_lower_rounded_down_9dp':str(Q((global_lo*10**9).numerator//(global_lo*10**9).denominator,10**9)),
    'G_upper_rounded_up_9dp':str(Q(-((-global_hi*10**9).numerator//(-global_hi*10**9).denominator),10**9)),
    'all_seven_signs_and_08704_bound_confirmed':True,
}
def contains(outer,inner):
    lo,hi=map(Q,outer); a,b=map(Q,inner)
    assert lo<=a<=b<=hi,(outer,inner)
frozen=json.loads((ROOT/'../../full/cert2_g93adjQ32_M7680.json').read_text())
contains(frozen['T0g'],out['enclosures']['T0g'])
contains(['-1.8485','-0.8704'],out['enclosures']['B1_eta'])
out['checks']=['T0g inside the cited M7680 interval','B1(eta) inside the widened cited log range']
(ROOT/'p6_independent.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
