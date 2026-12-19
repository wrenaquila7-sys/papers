"""Validated P7 T0(g), Phi_g and global diagonal, independent of cert2 and DPL.

For a=4/15, b=1/2, r=1/u on (a,b), G(t)=r*r(t)+r*r*r(t).
The triple convolution is uncapped for 3a<=t<=1<2a+b.
"""
from fractions import Fraction as Q
import json
import os
from pathlib import Path
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
from flint import acb, arb, ctx, fmpq

ROOT=Path(__file__).resolve().parent
ctx.prec=160;ctx.threads=1
A=Q(4,15);B=Q(1,2)
def ar(q):
    q=Q(q);return arb(fmpq(q.numerator,q.denominator))
def aq(q):return acb(ar(q))
def interval(lo,hi):return ar(lo).union(ar(hi))
def enc(v):
    if isinstance(v,acb):
        assert v.imag.contains(0);v=v.real
    assert v.is_finite()
    return [str(v.lower().fmpq()),str(v.upper().fmpq())]
a=aq(A);b=aq(B)
def rr(tq):
    t=aq(tq);lo=max(A,tq-B);hi=min(B,tq-A)
    return ((aq(hi)/(t-aq(hi))).log()-(aq(lo)/(t-aq(lo))).log())/t if lo<hi else aq(0)
def rrr(tq):
    if tq<=3*A:return aq(0)
    assert tq<2*A+B
    t=aq(tq)
    return 2*acb.integral(lambda v,analytic: ((v-a)/a).log(analytic=analytic)/(v*(t-v)),aq(2*A),aq(tq-A))
R3_at_1=rrr(Q(1))/6
values={'R3_at_1':R3_at_1,'T0g':-6*R3_at_1,'Phi_g':2*R3_at_1,
        'B_abs_eta':rr(Q(29,30))+rrr(Q(29,30)),
        'B_abs_alpha':rr(Q(11,15)),
        'B_abs_max':rr(Q(23,30)),
        'two_R2_eta':rr(Q(29,30)),'six_R3_eta':rrr(Q(29,30))}
# On [11/15,23/30], rrr=0 and rr'=2[t/(t-a)-log((t-a)/a)]/t^2>0.
# On [23/30,4/5], rrr=0 and rr'=-2 log(b/(t-b))/t^2-2/[t(t-b)]<0.
# On [4/5,29/30], with p(v)=log((v-a)/a)/v and d=t-3a,
# G'=rr'+2p(t-a)/a - 2d int_0^1 p(2a+dy)/(t-2a-dy)^2 dy.
# Bound this integral by ball arithmetic on all (t,y) rectangles.
aa=ar(A);bb=ar(B);Nt=256;Ny=128
ders=[]
for i in range(Nt):
    tl=3*A+(Q(29,30)-3*A)*Q(i,Nt)
    th=3*A+(Q(29,30)-3*A)*Q(i+1,Nt)
    t=interval(tl,th);d=t-3*aa
    total=ar(0)
    for j in range(Ny):
        y=interval(Q(j,Ny),Q(j+1,Ny));v=2*aa+d*y
        total+=((v-aa)/aa).log()/(v*(t-v)**2)/Ny
    p_end=((t-2*aa)/aa).log()/(t-aa)
    derivative=-2*(bb/(t-bb)).log()/t**2-2/(t*(t-bb))+2*p_end/aa-2*d*total
    e=enc(derivative);assert Q(e[1])<0,(i,e)
    ders.append(e)
assert Q(enc(values['B_abs_eta'])[1])<Q(enc(values['B_abs_alpha'])[0])
assert Q(enc(values['B_abs_eta'])[0])>Q('0.5669')
J=json.loads((ROOT/'../../full/cert2_p7r_M23040.json').read_text())
K=json.loads((ROOT/'p7_kernels.json').read_text())
for key,field in [('T0g','T0g'),('Phi_g','Phi_g')]:
    lo,hi=map(Q,enc(values[key]));a0,b0=map(Q,K[field]);assert a0<=lo<=hi<=b0
out={'precision_bits':ctx.prec,'threads':ctx.threads,
     'cpu_affinity':sorted(os.sched_getaffinity(0)),
     'task_count':len(list(Path('/proc/self/task').iterdir())),
     'enclosures':{k:enc(v) for k,v in values.items()},
     'display':{k:str(v.real) for k,v in values.items()},
     'derivative_rectangles':[Nt,Ny],
     'derivative_interval_on_4_5_to_29_30':[str(min(Q(e[0]) for e in ders)),str(max(Q(e[1]) for e in ders))],
     'global_diagonal_minimum_at_sigma_eta':True,
     'global_diagonal_maximum_at_sigma_7_30':True,
     'T0g_Phi_g_inside_engine_intervals':True}
assert ctx.threads==out['task_count']==1
(ROOT/'p7_independent.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
print('ALL INDEPENDENT INTEGRAL AND DIAGONAL CHECKS PASS')
