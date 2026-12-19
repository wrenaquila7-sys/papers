"""Upper left sums for BJS (15)-(17). Fixed-point integers; Arb only for h."""
from pathlib import Path
from flint import arb, ctx
import json
from sieve_constants import tab
ctx.prec = 512
ctx.threads = 1
H, last_n, unit = 2048, 60, 2**384
# The integer denominator <= unit * 2e^2 h((i+1)/H).
den = [0]*((last_n+2)*H+1)
for i in range(H,len(den)):
    s=arb(i+1)/H
    h=arb(-2).exp() if s <= 2 else (-s).exp()
    if s > 3:
        h *= 3/s
    den[i]=int((unit*2*arb(2).exp()*h).lower().floor().unique_fmpz())
upper=[0]*H + [((3*H-i)*unit+i-1)//i for i in range(H,3*H+1)]
bounds=[[1,1]]
for n in range(2,last_n+1):
    end=(n+2)*H
    cut=(3 if n%2 else 2)*H
    start=(1 if n%2 else 2)*H
    future=[0]*(end+1)
    total=0
    for i in range(end,cut-1,-1):
        total+=upper[i-H]
        future[i]=(total+i-1)//i
    for i in range(start,cut):
        future[i]=(total+i-1)//i
    # Left grid value bounds f_n on the cell; h at its right bounds h below.
    num,divisor=0,1
    for i in range(start,end):
        if future[i]*divisor > num*den[i]:
            num,divisor=future[i],den[i]
    bounds.append([num,divisor])
    val=(arb(num)/divisor)**(arb(1)/(n-1))
    print(n, val.str(11), 'tabulated', tab(n).str(5), 'covered' if val<tab(n) else 'raise for certification')
    upper=future
Path('results/cn_upper.json').write_text(json.dumps(bounds)+'\n')
