"""Arb evaluation of the score of the regular tetrahedron of circumradius one.

All six edges have T = 1, a knot of table.dat, and dihedral angle
arccos(1/3). The script prints the unpriced score Y, the four prices
and the least scores with six, five and four labels equal to five.
"""
from flint import arb as A, ctx
from pathlib import Path
ctx.prec = 200
pi = A.pi()
db = 5*A(5).sqrt()*pi/24
mu = db*(A(5)/12 + 25/(4*pi)*(1 - 2/A(3).sqrt()))
rows = [list(map(int, r.split())) for r in Path('table.dat').read_text().splitlines()]
row = [r for r in rows if r[0] == 10000]
assert len(row) == 1
g3, g4, g4a, g4b, g5, g5a, g6, g7 = [A(x)/10**6 for x in row[0][1:]]
t = (A(1)/3).acos()
# Solid angles 4(3t - pi), and 3V = 8/(3 sqrt 3).
Y = A(27).sqrt()/(8*mu)*(4*(3*t - pi) - db*8/(3*A(3).sqrt()))
def clip(q, k, c):
    lo, hi = -(k - 1)*A(c), A(c)
    assert q < lo or (lo < q < hi) or q > hi
    return lo if q < lo else (q if q < hi else hi)
q4 = t - pi/2
q5 = t - 2*pi/5
G3 = g3*(t - 2*pi/3)
G4 = g4*q4 + g4a*clip(q4, 4, '.012') + g4b*clip(q4, 4, '.045')
G5 = g5*q5 + g5a*clip(q5, 5, '.028')
G6 = g6*(t - pi/3)
assert G5 < 0 < G6 < G4 < G3
six = Y + 6*G5
five = Y + 5*G5 + G6
four = Y + 4*G5 + 2*G6
print('Y', Y.str(10), 'G3', G3.str(10), 'G4', G4.str(10), 'G5', G5.str(10), 'G6', G6.str(10))
print('least score with six fives', six.str(10))
print('least score with five fives', five.str(10))
print('least score with four fives', four.str(10))
assert A('-.2047') < six < A('-.2046')
assert A('-.0378') < five < A('-.0377')
assert A('.1292') < four < A('.1293')
assert A('-.1959') < Y < A('-.1958')
assert A('-.00147') < G5 < A('-.00146') and A('.16548') < G6 < A('.16549')
print('regular tetrahedron PASS')
