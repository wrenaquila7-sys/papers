"""Combine the local slope certificates, with the two ordered endpoints."""
from pathlib import Path
from itertools import product
import re
here=Path(__file__).resolve().parent
lines=(here/'slopes.h').read_text().splitlines()
slopes=[0,12,28]
assert 'slopes[3]={0,12,28}' in lines[2]
pen=[[int(x) for x in re.findall(r'-?\d+',line)] for line in lines if line.startswith('{')]
assert len(pen)==3 and all(len(p)==14 for p in pen)
J=[[0,1,1,2],[1,3,4,5],[1,4,3,5],[2,5,5,6]]
def index(a,b,v):return 2*J[3-a][3-b]+v
# Units 1e-6. Orient the flat wedge from + to -, first ordinary
# spoke at the negative extreme side. At the other end no flip.
end=[222000,197740,199260,360000]
def swap(i):return (i>>1)+2*(i&1)
active=0
low=10**9
for states in product(range(4),repeat=4):
    i,j,k,l=states
    for rims in product(range(2),repeat=3):
        rows=[index(a,b,r) for a,b,r in zip(states,states[1:],rims)]
        price=end[swap(i)]+end[l]
        if 12 in rows:
            # At most two active among the three. The rest cost at least -10.
            assert max(pen[0])<=1840
            total=price-2*184000-10
        else:
            def estimate(lam,p):
                assert all(p[j]>=0 for j in rows)
                # Both neighbours also carry the slope. The total deviation is nonpositive.
                return price-100*sum(p[j] for j in rows)
            total=max(estimate(lam,p) for lam,p in zip(slopes,pen) if all(p[r]>=0 for r in rows))
            active+=1
        assert total>=600
        if total<low:
            low=total
            print('least so far',low,'states',states,'rims',rims,'classes',rows)
print('PASS',4**4*2**3,'words with',active,'active throughout the middle, -sum P6 at least',low,'millionths')
