"""Newton differences instead of the producer's Lagrange interpolation."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
import json
assert __debug__
base=Path(__file__).resolve().parent
rows={}
for n in range(6,41):
    data=json.loads((base/'pat'/('patterns_n%d.json'%n)).read_text())
    assert data['cub']==data['cub_alt']
    assert data['pats6']==[[3,3],[3,2,1],[3,1,1,1],[2,2,2],[2,2,1,1],[2,1,1,1,1],[1,1,1,1,1,1]]
    e=n*(n-3)//2
    for name,c in [('E',[e,-2*e,e]),('L',[n-1,(n-1)*(n-4),-(n-1)*(n-3)])]:
        got={tuple(json.loads(k)): F(v) for k,v in data['quad'][name].items()}
        assert got==dict(zip([(2,2),(2,1,1),(1,1,1,1)],c)),(name,n,got)
    rows[n]=[F(a)*36*(n*(n-1)*(n-2))**2*(2*(n-2) if j==3 else 4)
             for j,table in enumerate(data['cub']) for row in table for a in row]
    assert len(rows[n])==196 and all(a.denominator==1 for a in rows[n])
for j in range(196):
    d=[int(rows[n][j]) for n in range(6,21)]
    c=[]
    while d:
        c.append(d[0]);d=[b-a for a,b in zip(d,d[1:])]
    def newton(n):
        return sum(comb(n-6,i)*u for i,u in enumerate(c))
    for n in range(21,41):
        assert newton(n)==rows[n][j],(j,n)
    assert newton(40)!=rows[40][j]+1
print("all n=6..40 quadratic tables and patterns checked")
print("196 Newton series from n=6..20 agree at all n=21..40, unit changes refused")
print("PASS")
