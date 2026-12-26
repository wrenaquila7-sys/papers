"""controls.py: positive controls for the numerical checks of Section 5. Each control recomputes one inequality of the section with
one parameter or constant pushed past what the proof can afford and asserts that the inequality then FAILS. The script exits with
status 0 only if every control fails as expected. Run: python3 controls.py   (python-flint 0.9.0)
"""
from flint import arb, ctx, fmpq
ctx.prec = 256
A = arb
g = A.const_euler()
D = lambda l: 1/(10*l*l) + 4/(15*l**3)
n_controls = 0


def must_fail(name, holds, val=None):
    global n_controls
    assert not holds, 'control did not fail: ' + name
    n_controls += 1
    print('FAILS AS EXPECTED  %-70s %s' % (name, '' if val is None else val.str(8, radius=False)))


# (a) 13 small prime factors in Proposition 20 (this would give K = 17): coefficient c13 of the same majorant, B_1 = 4.52
Bj = [None, fmpq(113, 25)] + [fmpq(1, 12**j) + fmpq(1, (j-1)*12**(j-1)) for j in range(2, 20)]
c = [fmpq(1)]
for n in range(1, 15):
    c.append(sum(Bj[j]*c[n-j] for j in range(1, n+1))/n)
v = A('0.68')*A('0.99') - A('3.6')*3*A(c[13])
must_fail('(a) Proposition 20 with 13 small factors: 0.68*0.99 - 3.6*3*c13 > 0', v > 0, v)
# (b) the left end pushed down to L = 2600: the base moduli 1155k no longer fit with the level N^0.17
L = A(2600)
lb = (A(1155).log() + 98*L.log())/L
must_fail('(b) Proposition 20 at L = 2600: (log 1155 + 98 log L)/L < 0.2861', lb < A('0.2861'), lb)
# (c) 15 small factors (k < W^15) at L0: the same level test
L0 = A(273686)/100
lb15 = (A(1155).log() + 105*L0.log())/L0
must_fail('(c) Proposition 20 with k < W^15 at L0: (log 1155 + 105 log L0)/L0 < 0.2861', lb15 < A('0.2861'), lb15)
# (d) T0 = L^100 in Lemma 21: the box leaves the region of (I11) (log M up to 114 log L)
must_fail('(d) Lemma 21 with T0 = L^100: 9.645908801*114 < 1000', A('9.645908801')*114 < 1000, A('9.645908801')*114)
# (e) Delta = 1/(800 log L) in Lemma 21: the box leaves the region of (I11)
must_fail('(e) Lemma 21 with Delta = 1/(800 log L): 9.645908801*84 < 800', A('9.645908801')*84 < 800, A('9.645908801')*84)
# (f) Lemma 18 at u = 500 instead of 20000: the excess exceeds log 1.01
u = A(500)
ex = 2*D(u.log()) + 1/u + 2/(u-2)
must_fail('(f) Lemma 18 at u = 500: 2D(log u) + 1/u + 2/(u-2) < log 1.01', ex < A('1.01').log(), ex)
# (g) Lemma 19 with log L = 34 (beyond e^32.72): the bound for b_1 exceeds 4.52
s11 = sum(A(1)/p for p in [2, 3, 5, 7, 11])
b1 = (7*A(34)).log() + A('0.264') + A(1)/(10*55*55) + A(4)/(15*55**3) - s11 + A(1)/12
must_fail('(g) Lemma 19 with log L = 34: b_1 bound < 4.52', b1 < A('4.52'), b1)
# (h) Lemma 17 with 1.9 in place of e: the same upper bound for prod_p (1 + 1/(p(p-1))) as in check_a.py (Euler product over the
# primes below 10^4 times exp(10^-4)) is not below 1.9
P = 10**4
isp = bytearray([1])*(P + 1)
isp[0] = isp[1] = 0
for i in range(2, int(P**0.5) + 1):
    if isp[i]:
        isp[i*i::i] = bytearray(len(isp[i*i::i]))
prod = A(1)
for p in range(2, P + 1):
    if isp[p]:
        prod *= 1 + A(1)/(p*(p - 1))
up = prod*(A(1)/P).exp()
must_fail('(h) Lemma 17 with 1.9 in place of e: prod_{p < 10^4}(1 + 1/(p(p-1))) exp(10^-4) < 1.9', up < A('1.9'), up)
# (i) Remark 16 with 8 in place of 9: the Akbary-Hambrook bound at L0 (c0 = 48.84, as in check_a.py and route2_ah.py)
L, c0 = L0, A('48.84')
W = L**7
ex = lambda c: (c*L).exp()
ah = c0*L**A('3.5')*(8/W + 16*ex(A('0.96') - 1) + 6*A(2)**A('1.5')/(1 - A(2)**A('-0.5'))*ex(A(2)/3 + A('0.23') - 1)
                     + 10*L*ex(A(5)/6 - 1))*L**3 + 1
must_fail('(i) Remark 16 with 8 in place of 9: the Akbary-Hambrook bound at L0 < 8', ah < 8, ah)
# (j) Lemma 21 with 0.3 in place of 2 in the zero counts from (I12): at L = 10^14, r = 2, u = T0 = L^70 the bound of (I12) exceeds
# 0.3 u log(ru) (its ratio to u log(ru) tends to 1/pi > 0.3)
L = A(10)**14
T0 = L**70
lr = (2*T0).log()
n12 = T0/A.pi()*(lr - (2*A.pi()).log() - 1) + A('0.298')*lr + A('4.358')
must_fail('(j) Lemma 21 with 0.3 in place of 2: (I12) bound at T0 <= 0.3 T0 log(2 T0)', n12 <= A('0.3')*T0*lr, n12/(T0*lr))
# (k) Remark 23 with 0.62825 in place of the bound 0.628287: (4/5)(0.62825 - L_low e^{-L_low/5}) no longer exceeds 0.4961
Ll = A(4*10**18).log()
d = A(4)/5*(A('0.62825') - Ll*(-Ll/5).exp())
must_fail('(k) Remark 23 with 0.62825 in place of 0.628287: (4/5)(0.62825 - L_low e^{-L_low/5}) > 0.4961', d > A('0.4961'), d)
print('controls.py: all %d controls failed as expected' % n_controls)
