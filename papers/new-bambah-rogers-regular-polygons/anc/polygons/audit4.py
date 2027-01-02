"""Short arithmetic and geometry checks supplementing the large runs."""
from family4 import *
from interval4 import coeff,mm,sy
from wall4 import price,b
import json
from pathlib import Path
z=sy.symbols('z',positive=True)
A,B=2/(3+z),2/(3-z)
C=[(2*A,A),(B,2*B),(-A,A),(-2*B,-B),(-A,-2*A),(B,-B)]
P=[(1,0),(0,1),(-1,-1)]
def checkzero(u):assert sy.factor(u)==0,u
checkzero(sum(det(C[i-1],C[i]) for i in range(6))-18*A*B)
checkzero(area(C[::2])-9*A*A)
for i in range(6):
    j=(-i)%3;s=(-1)**i
    c=mul(s,P[j]);v=add(sub(P[j-1],P[j-2]),mul(z,c))
    for t in (C[i-1],C[i]):checkzero(det(sub(t,c),v))
    checkzero(det(sub(C[i],C[i-1]),v))
    for k in range(i):
        print(i,k,sy.factor(det(sub(C[i],C[i-1]),sub(C[k],C[k-1]))))
print('C_t sides and area OK')
c0=coeff(F(1))
assert price(b)[1]==list(coeff(b))
t=2*sy.sqrt(3)-3
d,c=price(t)
p=[sy.expand(x) for x in c]
def f(x,y):return sum(k*x**i*y**j for k,(i,j) in zip(p,mm(d)))
def test(T):
    for U in permutations(T):
        e=edges(U)
        w=det(e[0],e[1])
        checkzero(w*w-1)
        checkzero(sum(f(x,y) for x,y in e))
test([(-sy.Rational(2,3),-sy.Rational(1,3)),(sy.Rational(1,3),-sy.Rational(1,3)),(sy.Rational(1,3),sy.Rational(2,3))])
q=sy.sqrt(3)/3
test([(-q,-q),(q,0),(0,q)])
print('equality at wall and upper interpolation OK')
rows=[line.split() for line in Path('verified-intervals.txt').read_text().splitlines() if line.startswith('PASS ')]
assert len(rows)==10
assert all(int(r[6])==132*(2*int(r[4])+2) for r in rows)
assert [(sum(int(r[6]) for r in band),sum(int(r[8]) for r in band)) for band in [rows[:1],rows[1:]]]==[(3168,37232),(21120,96052)]
assert 'PASS 4160 49038 17 6923' in Path('verified-wall.txt').read_text()
print('All ten rational intervals and the algebraic interval checked')
