"""Translate ONLY the frozen JSON. All proof arithmetic here uses fractions.
Run in code/ with Python 3, without -O. Output is a C++ header and a log.
"""
from fractions import Fraction as F
from math import factorial, isqrt, inf, nextafter
import json

if not __debug__:
    raise RuntimeError("Run without -O")


class B:
    def __init__(self, l, h=None):
        self.l = F(l)
        self.h = self.l if h is None else F(h)
        assert self.l <= self.h

    def __neg__(self):
        return B(-self.h, -self.l)

    def __add__(self, y):
        y = bound(y)
        return B(self.l+y.l, self.h+y.h)

    __radd__ = __add__

    def __sub__(self, y):
        return self + -bound(y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = bound(y)
        vals = [i*j for i in (self.l,self.h) for j in (y.l,y.h)]
        return B(min(vals), max(vals))

    __rmul__ = __mul__

    def __rtruediv__(self, y):
        assert self.l > 0
        return bound(y) * B(1/self.h, 1/self.l)

    def __truediv__(self, y):
        return self * (1/bound(y))

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        z = B(1)
        for _ in range(n):
            z *= self
        return z

    def __lt__(self, y):
        return self.h < bound(y).l

    def __gt__(self, y):
        return self.l > bound(y).h

    def integers(self, digits):
        d = 10**digits
        return self.l*d//1, -((-self.h)*d//1)

    def cpp(self):
        l, h = float(self.l), float(self.h)
        if l > self.l:
            l = nextafter(l, -inf)
        if h < self.h:
            h = nextafter(h, inf)
        assert F(l) <= self.l <= self.h <= F(h)
        return 'I(' + l.hex() + ',' + h.hex() + ')'


def bound(x):
    return x if isinstance(x,B) else B(x)


D = 10**85


def root(x):
    x = bound(x)
    return B(F(isqrt((D*D*x.l)//1),D), F(isqrt((D*D*x.h)//1)+1,D))


def show(name, x, digits=18):
    l, h = bound(x).integers(digits)
    print(f'{name} in [{l},{h}] * 10^-{digits}')


def arctan_inv(n):
    # Odd final index 79 gives a lower bound, 80 an upper bound.
    low = sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(80))
    return B(low, low+F(1,161*n**161))


p = 16*arctan_inv(5) - 4*arctan_inv(239)
pi = B(*(F(a,D) for a in p.integers(85)))
assert 3 < pi < 4

with open('../frozen/cert32_C.json') as f:
    data = json.load(f, parse_float=F)
with open('../frozen/consts32.json') as f:
    const = json.load(f)
assert data['rmax_deg'] == F('45.1')
assert data['node_scale'] == 2**30
assert set(data['nodes']) == {'LL','HL','HH'}
kap = B(data['kappa'])
assert kap.l == F('0.4226414624437597')

# Exact slope definitions from the spherical angles, not rounded decimals.
f = root(5)
g = root(3)
x = (3-f)/2
b = root((1+2/f)/3)
y = root((1-b)/(1+b))
sa = (2*y-x)/g
sb = (2*x-y)/g
m = (x*sa+2*y*sb)/3
# Solve the stationarity equations directly in (cos R, planar angles).
# The exact identities in REPORT.md give the derivative proof.
w = x*x+sa*sa
common = 2*(1+w)*(x*sa+2*y*sb)/3/(x*sa/(1+x*x)+2*y*sb/(1+y*y))
high = (common/(1+x*x)+(2*x*x-w)/3)/2
low = common/(1+y*y)+(2*y*y-w)/3-high

# Cross-check against the corner differential from the earlier read.
J = w/6
U = 2*root((5+f)/8)*(1+x*x)*sa
W = g*(1+y*y)*sb
for delta in [low-J-(U+2*b*W)/3, high-J-(b*U+(1+f/3)*W)/3]:
    assert -F(1,10**81) < delta < F(1,10**81)
print("Independent slope formulas agree within 1e-81")
assert high < low
for key, key2, value in [('mstar','tau0',m),('lam5','lam5',low),('lam6','lam6',high)]:
    show(key, value, 54)
    s = data[key]
    assert const[key2] == s
    unit = F(1, 10**len(s.split('.')[1]))
    assert F(s)-unit/2 < value < F(s)+unit/2
assert m < F(data['mstar'])
show('mstar - printed decimal at T0', m-F(data['mstar']), 57)
show('V32',60*m,45)
assert pi*high/3 < kap < pi*low/3
show('pi*lambda6/3',pi*high/3)
show('kappa',kap)
show('pi*lambda5/3',pi*low/3)
show('X coefficient',(2*pi*low-6*kap)/5)
show('Y coefficient',kap-pi*high/3)

# cos(RMAX) is bounded by the degree 30 and 32 partial sums.
t = pi*data['rmax_deg']/180
assert 0 < t < 1
co = sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(16))
co += B(0,(t**32).h/factorial(32))
rcut = B('0.415236323')
example = B("0.41523632")
assert co < (1-example**2)/(1+example**2)
lim = B('0.706')
assert (1-rcut**2)/(1+rcut**2) < co < lim
show('cos(45.1 deg)',co)
# Lower bound for the full empty cap. Derivative in units pi/3 increases in c.
assert 2*(32/(31-lim))**3 - 1 - 1/lim**2 < 0
cap = pi/3*(1/lim-lim+32*((32/(31-lim))**2-1))
assert 60*m < cap
show('B(0.706)',cap)
u = root(341)
inner = pi/3*((65-3*u)/135+32*((3072/(2901-u))**2-1))
assert 60*m < inner
show('smaller-cap argument at cos R0=5/6',inner)

# The input knots are exact multiples of 1/100. The extra strip on each
# upper side represents clipping by repeating the last row and column.
def knots(key):
    a = [F(s)*100 for s in data[key]]
    assert all(x.denominator == 1 for x in a)
    assert a[0] == 0 and all(i<j for i,j in zip(a,a[1:])) and a[-1] < 400
    return list(map(int,a)) + [400]


def array(a):
    return '{' + ','.join(array(i) if type(i)==list else str(i) for i in a) + '}'


X, Y = knots('theta_knots'), knots('s_knots')
tables = []
for key in ['HH','HL','LL']:   # count L endpoints
    grid = data['nodes'][key]
    assert len(grid) == len(X)-1
    for row in grid:
        assert len(row) == len(Y)-1 and row[0] == 0
        assert all(type(v)==int and 0<=v<2**30 for v in row)
        assert all(v<=w for v,w in zip(row,row[1:]))
    print(key,len(grid),'x',len(grid[0]),'zero column and rowwise monotonicity OK')
    ext = [row+[row[-1]] for row in grid]
    tables.append(ext+[ext[-1]])
with open('frozen.hpp','w') as out:
    print('// Generated by prepare.py. Endpoints below are exact binary64 literals.',file=out)
    for name,z in [('PI',pi),('R_CUT',rcut),('L5',low),('L6',high),('MSTAR',m),
                   ('KAPPA',kap),('EXAMPLE_R',example),('TA',x),('TB',y),('SA',sa),('SB',sb)]:
        print('const I',name,'=',z.cpp()+';',file=out)
    print(f'constexpr int NX={len(X)}, NY={len(Y)};',file=out)
    print('constexpr int X[NX] = '+array(X)+';',file=out)
    print('constexpr int Y[NY] = '+array(Y)+';',file=out)
    print('constexpr int node[3][NX][NY] = '+array(tables)+';',file=out)
