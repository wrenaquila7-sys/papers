"""Additional rational checks on constants in Sections 1, 3 to 5, 7 and 8."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError('Assertions must be on')


def positive_quadratic(a, b, c):
    assert a > 0 and 4*a*c > b*b


# S^2, A_0^2 and the volume comparison (2).
S2 = Q(32**2, 125)
A02 = Q(27, 4)
assert 16*S2 == Q(16384, 125)
assert (22*8)**2 < 16*S2*9**2*3

# Section 3. Replace the radicals by rational bounds in the safe direction.
Slo = Q('2.862')
assert Slo**2 < S2
assert A02*(3+Q(1, 12))**2 < 9*S2
assert 27 < 4*S2
assert Q('.894')**2 < Q(4, 5) < Q('.90')**2
assert 12**2*A02*Q(4, 5)**2*(1-Q('.894'))**2 < S2
A = Q(16, 5)
assert 4*A-A*A/(2*Q(22, 7)) < 4*Slo
assert A*A*(4-A) == S2

# Section 4. Check the quadratic lower bounds and the endpoint
# and derivative for the decreasing function of D.
assert Q('.448')**2 > Q('.2')
assert 3+Q('.448') < 5*Q('.715')
assert Slo/4 > Q('.715') and S2/16 > Q('.71554')**2
a = Q('1.6')
positive_quadratic(a*Slo/3-Q(8, 9), -a/3,
                   (a*Q('.862')-Q('.64'))/3-Q(1, 9))
positive_quadratic(Slo, -1, Q('.862')-Q('.77'))
positive_quadratic(Q('4.293'), -2, Q('.293'))
assert 3*Slo/2 == Q('4.293')
D = Q('.9')
assert Slo/D-3 == Q('.18')
assert 2-2*Slo/3 == Q('.092') and 2*Slo/9 == Q('.636')
assert Q('.092')+Q('.636')**2/4 < Q('.44')**2
assert (8*D/9+((Slo/D-Q('2.44'))**2+2*(Slo/D-3)**2)/3) > Q('1.004')
assert Q(8, 9)-2*Slo/(3*D**2)*(3*Slo/D-Q('8.44')) < 0

# The last tangent plane. All decimal literals are parsed as fractions.
x, y, z = map(Q, ('.33', '.20', '.47'))
w = x*y+y*z+x*z
assert x+y+z == 1 and w == Q('.3151')
assert 2*z*Q('.77')-x*Q('1.45') > 0
assert Q('6.928')**2 < 48
a, g = Q('.734'), Q('1.12')
r, l, m = 1+g-2*a, 2*a-1, 4*a-g-1
b = Q('6.928')*Q('.71554')
f = x*r*r+y*l*l+z*m*m+8*w/9*(b/a-5+5*(g-1)**2)
fa = -4*x*r+4*y*l+8*z*m-8*w/9*b/a**2
fg = 2*x*r-2*z*m+8*w/9*10*(g-1)
assert f == Q(34695848033, 34406250000)
assert fa == Q(179376503, 37881281250) and fg == Q(-23, 37500)
for u, v in product((Q('.71'), Q('.90')), (0, Q('1.45'))):
    assert f+fa*(u-a)+fg*(v-g) > 1

# Squared values of the maxima for the prism and wall bounds.
h2 = Q(12, 5)
assert h2*(Q(48, 5)-4*h2/3)**2/12 == S2
rho = Q(2, 3)
wall2 = A02*4*(1-rho*rho)*(1+rho)**4
assert wall2 == Q(25**2*15, 81) < 16*S2
assert 3*S2 > 16  # H > 2 in the reduced projected basis

# Both sides are quadratic in rho, so three values check the identity.
for k, rho in product((2, 3, 4, 6, 9, 12), (0, Q(1, 2), 1)):
    slack = k*k-(k-1)*(1+rho)**2-k*(k-1)*(1-rho*rho)
    assert slack == (1-(k-1)*rho)**2

print('Arithmetic PASS')
