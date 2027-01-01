"""Exact arithmetic checks for the determinant, prism, layer and four-point estimates."""
from fractions import Fraction as Q
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Section 1. Compare positive constants by their squares.
S2 = Q(32, 5)**2 / 5
A02 = Q(27, 4)
assert A02 == 3*Q(3,2)**2
assert 9*S2 > 8**2 and S2 > A02 and S2 > 2**2
assert 4**2 * Q(4, 5)**3 == S2  # determinant of the scaled body-centred lattice, squared
print("Determinant constants PASS")

# Section 2. All the identities on the grid have degree at most two
# in each independent variable, so three distinct values suffice.
values = (Q(-1), Q(0), Q(1))
for a, b in product(values, repeat=2):
    c = 1-a-b
    total = 0
    for x, y, z in ((a,b,c), (b,c,a), (c,a,b)):
        heights = (0,x,1-z,1)
        vertical = sum((u-v)**2 for u,v in combinations(heights, 2))
        assert vertical == 1+2*y+2*x*x+2*z*z+y*y
        total += vertical
    assert total/3 == Q(5,3)*(1+a*a+b*b+c*c)
assert Q(5,3)*(1+Q(1,3)) == Q(20,9)
for x,y,z in product(values, repeat=3):
    # Variables are squared side lengths. H is 16 times the squared area.
    B = x+y+z
    H = 4*x*y-(x+y-z)**2
    assert B**2-3*H == 2*((x-y)**2+(y-z)**2+(z-x)**2)
    assert sum(2*B-u for u in (x,y,z))/3 == Q(5,3)*B
c, d = Q(3,5)*16, Q(3,5)*Q(20,9)
assert (c,d) == (Q(48,5),Q(4,3))
h2 = c/(3*d)  # derivative of h(c-dh^2) vanishes here
assert h2 == Q(12,5) and h2*(c-d*h2)**2/12 == S2
print("Prism averages, triangle inequality and maximum PASS")

# Section 3. A parabola u - k u^2 has maximum 1/(4k).
slab = Q(1,12)
assert slab == Q(1,4*3) and A02*(3+slab)**2 < 9*S2
assert 4*(2+Q(1,8)) == Q(17,2)
assert Q(17,2)**2 < 9*S2
# The derivative of (1-u^2)(1+u)^2 is 2(1+u)^2(1-2u).
s = Q(1,2)
assert 16*(1-s*s)*(1+s)**2 == 27 < 4*S2
A = Q(16,5)
assert Q(8,3)**2 < S2 < A**2 and A**2*(4-A) == S2
print("Layer and area comparisons PASS")

# Section 4. Check the truncation of the representative search.
D = Q(4,5)
assert Q(7,10)**2 < S2/16 < D*D
assert Q(51,100) < Q(72,100)**2
assert (Q(14,10)-Q(72,100))**2 > Q(2,5)
assert (Q(3,2)*Q(7,10))**2 > Q(2,5)

# In row 1 use coordinates (1,X,Y,k,Ds/x,Dt/y), in row 2 exchange
# X and Y as well as Ds/x and Dt/y. Entries are affine, so evaluation
# at zero and each unit vector checks every coefficient.
O, U, V, W = (0,0), (1,0), (0,1), (1,1)
for m in range(6):
    X,Y,k,p,q = [Q(int(i == m)) for i in range(5)]
    P, T = 1-X+Y-2*p, 1-Y+X-2*q
    r1 = {O:1, U:1-X, V:P+X-2*k, W:P}
    r2 = {O:1, U:T+Y-2*k, V:1-Y, W:T}
    for i,j in product((-1,0,1), repeat=2):
        a, b = (1+i)%2, j%2
        assert r1[a,b] == 1-X+i*i*X+j*j*Y-2*abs(i*j)*k-2*abs(j)*p
        assert r2[b,a] == 1-Y+i*i*Y+j*j*X-2*abs(i*j)*k-2*abs(j)*q
    # For the first four pairs drop the nonnegative remainders X-2k
    # and Y-2k. In the other cases retain the stated centre separation.
    seen = set(product((V,W),(U,W)))
    assert len(seen) == 4
    assert 1-(P+T)/2 == p+q
    for C,E in seen:
        excess = (X-2*k if C == V else 0) + (Y-2*k if E == U else 0)
        assert 1-(r1[C]+r2[E])/2 == p+q-Q(1,2)*excess
    for C,E,dist2,bound in ((V,V,0,k+p), (U,U,0,k+q),
                            (U,V,X+Y-2*k,(X+Y+2*k)/4),
                            (W,V,X,X/4+p), (U,W,Y,Y/4+q)):
        assert 1-Q(1,2)*(r1[C]+r2[E])-Q(1,4)*dist2 == bound
        seen.add((C,E))
    assert seen == set(product((U,V,W),repeat=2))

goal = Q(64,125)
assert S2/16 == goal == D**2*(1-Q(1,5))
assert D < Q(5,6) and 4*D**5*(1-D) == goal**2
assert Q(3,4)*D**2 < goal
assert D**2 < Q(2,3) and 1-D**2 == Q(3,5)**2
assert D**2*(D**2/4+Q(3,5)) == Q(304,625) < goal
print("Four-point table, nine pairs and endpoints PASS")
