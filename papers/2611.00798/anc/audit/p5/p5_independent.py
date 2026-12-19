"""Validated P5 integrals, independent of DPL and the certificate engine."""
from fractions import Fraction as Q
import json
from pathlib import Path
from flint import acb, ctx, fmpq

ROOT = Path(__file__).resolve().parent
ctx.prec = 160
ctx.threads = 1
def aq(q):
    q = Q(q)
    return acb(fmpq(q.numerator, q.denominator))

a = aq(Q(1, 5))
def r3_at1(cap):
    """r=1/u on (1/5,cap): r*r*r(1)/3!."""
    b = aq(cap)
    lower, split, upper = max(Q(2, 5), 1-cap), Q(1, 5)+cap, min(2*cap, Q(4, 5))
    left = acb.integral(lambda t, analytic: ((t-a)/a).log(analytic=analytic)/(t*(1-t)), aq(lower), aq(split))
    right = acb.integral(lambda t, analytic: (b/(t-b)).log(analytic=analytic)/(t*(1-t)), aq(split), aq(upper))
    return (left+right)/3

R3half = r3_at1(Q(1, 2))
R3five12 = r3_at1(Q(5, 12))
R3bin4 = R3half-R3five12
# At t=1, Phi03=2R3 and the twisted T0=-6R3, also for each cap.
T0g = -6*R3bin4
Phi_g = 2*R3bin4
# B_j(sigma)=(-1)^(j+1) 2*(r*(R2 1_[1/2,infinity)))(1-sigma).
# At sigma=alpha, t=4/5, v in [1/5,3/10], t-v in [1/2,3/5].
t = aq(Q(4, 5))
Balpha = 2*acb.integral(lambda v, analytic: ((t-v-a)/a).log(analytic=analytic)/((t-v)*v), a, aq(Q(3, 10)))
values = dict(R3_cap_half=R3half, R3_cap_5over12=R3five12, R3_bin4=R3bin4, T0g=T0g, Phi_g=Phi_g, Balpha=Balpha)
def enclosure(v):
    assert v.is_finite() and v.imag.contains(0)
    return [str(v.real.lower().fmpq()), str(v.real.upper().fmpq())]

out = {'precision_bits': ctx.prec, 'threads': ctx.threads,
       'enclosures': {k: enclosure(v) for k,v in values.items()},
       'display': {k: str(v.real) for k,v in values.items()}}
for M in (3600, 7200):
    run = json.loads((ROOT/f'p5_rerun_M{M}.json').read_text())
    diag = json.loads((ROOT/f'p5_diagnostics_M{M}.json').read_text())
    for name, outer in [('T0g',run['T0g']), ('Phi_g',diag['PHIG1']), ('Balpha',diag['B_at_alpha']['3'])]:
        lo,hi = map(Q,outer)
        a0,a1 = map(Q,out['enclosures'][name])
        assert lo <= a0 <= a1 <= hi
assert Q(out['enclosures']['Balpha'][1]) < Q('0.8251')
out['strict_counterexample_to_spec_B_bound'] = True
(ROOT/'p5_independent.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
