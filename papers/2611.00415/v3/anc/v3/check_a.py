"""check_a.py: first implementation of the numerical checks of Section 5 (the range log N >= 2736.86).

Every inequality is checked in 256-bit ball arithmetic (python-flint), with each decimal input enclosed in a ball that contains
its exact value, and the recurrence of Lemma 19 (the bound for the sum of 1/phi(k)) in exact rational arithmetic. A failed check
raises AssertionError and the script exits with a nonzero status. Inequalities between a constant and a quantity that decreases
in L are checked at the left end of the range where they are used: L0 = 2736.86 for Lemmas 15-19 and Proposition 20, L = 10^14
(below e^32.72) for Lemma 21 and Proposition 22.

The block marked CORE is the check written with the replacement proof. The block marked ADDED covers the remaining numerical
statements of the section as printed, among them the product in Lemma 17 (an Euler product with a bound for its tail), the two zero
counts taken from (I12) in Lemma 21, and the values that Remark 23 quotes for the conditions of Lemmas 6 and 8 of Section 3, which are
recomputed here as enclosures from prime sums up to 10^6 (Mertens' constant and the sums of order at most 4), 10^4 (orders 5 to 30)
and 1000 (higher orders), with tails bounded through (I3). check_b.py is a separately written second implementation.
Run: python3 check_a.py   (python-flint 0.9.0; a few seconds)
"""
from fractions import Fraction as F
from math import gcd
from flint import arb as A, ctx

ctx.threads, ctx.prec = 1, 256
n_checks = 0


def ok(name, cond):
    global n_checks
    assert cond, name
    n_checks += 1
    print('PASS', name)


# ---------------------------------------------------------------- CORE
# Lemma 19: exact rational recurrence n c_n = sum_{j<=n} B_j c_{n-j}, B_1 = 4.52, B_j = 12^-j + 12^(1-j)/(j-1)
B = [0, F(113, 25)] + [F(1, 12**j) + F(1, (j-1)*12**(j-1)) for j in range(2, 15)]
c = [F(1)]
for n in range(1, 15):
    c.append(sum(B[j]*c[n-j] for j in range(1, n+1))/n)
ok('Lemma 19: 0.025736 < c14 < 0.025737 < 0.026 (exact rationals)', F(25736, 10**6) < c[14] < F(25737, 10**6) < F(26, 1000))

g, pi = A.const_euler(), A.pi()
D = lambda x: 1/(10*x*x) + 4/(15*x**3)
pr = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
Bm = g + sum((1-A(1)/p).log()+A(1)/p for p in pr)
ok("Mertens' constant B < 0.264 (Euler product truncated at 47, all omitted terms negative)", Bm < A('.264'))
L = A('2736.86')
t = L.log()
W = L**7
ok('log W = 7 log L0 > 55 and 7 log L0 < L0/6 (so W < z)', 7*t > 55 and 7*t < L/6)
ok('Lemma 15: 5 L^4 e^{-L/25} < 1 at L0', 5*L**4*(-L/25).exp() < 1)
ok('Lemma 15: 5 L^5 e^{-0.11 L} < 1 at L0', 5*L**5*(-11*L/100).exp() < 1)
ok('Lemma 15: 2W(L e^{-L/20} + e^{-L/25}) < 0.01 at L0', 2*W*(L*(-L/20).exp()+(-L/25).exp()) < A('.01'))
ok('Lemma 17: e(1/L0 + 0.46) < 1.3', A(1).exp()*(1/L+A('.46')) < A('1.3'))
u = A(20000)
ok('Lemma 18: exp(2D(log u) + 1/u + 2/(u-2)) < 1.01 at u = 20000', (2*D(u.log())+1/u+2/(u-2)).exp() < A('1.01'))
ok('Proposition 20: 42 log L0/1.01 > 320', 42*t/A('1.01') > 320)
x, y = A(270)/101, A(102)/101
ok('(6): f(2.70/1.01) = 2e^gamma log(t-1)/t > 0.68', 2*g.exp()*(x-1).log()/x > A('.68'))
ok('(6): F(2.70/1.01) < 1.34 and F(1.02/1.01) < 3.6', 2*g.exp()/x < A('1.34') and 2*g.exp()/y < A('3.6'))
ok('Proposition 20: log 1155 < L0/100', A(1155).log() < L/100)
ok('Proposition 20: (log 1155 + 98 log L0)/L0 < 0.2861', (A(1155).log()+98*t)/L < A('.2861'))
ok('Proposition 20: 480/(840 L0) + 480(2 e^{-L0/2} + L0 e^{-L0}) < 0.01', A(480)/(840*L)+480*(2*(-L/2).exp()+L*(-L).exp()) < A('.01'))
ok('Lemma 19: log(7*32.72) + 0.264 + D(55) - sigma_11 + 1/12 < 4.52',
   (7*A('32.72')).log()+A('.264')+D(A(55))-sum(A(1)/p for p in pr[:5])+A(1)/12 < A('4.52'))
ok('Proposition 20: 0.68*0.99 - 3.6*3*0.026 > 0.39', A('.68')*A('.99')-A('3.6')*3*A('.026') > A('.39'))
ok('Proposition 20: 0.39*320/480 - 120/L0 > 0.21', A('.39')*320/480-120/L > A('.21'))
L = A(10)**14
t = L.log()
ok('Lemma 21: 10^14 < e^32.72', L < A('32.72').exp())
ok('Proposition 22: 20001 + 42 log L < L/100, and Lemma 21: 110000 log^2 L < L, at L = 10^14', 20001+42*t < L/100 and 110000*t*t < L)
ok('Lemma 21: 154 log L < L^2 and 40(77 log L + 1) < L^10', 154*t < L**2 and 40*(77*t+1) < L**10)
ok('Proposition 22: exp(1.264 + D(L/6)) < 4', (A('1.264')+D(L/6)).exp() < 4)
ok('Proposition 22: 0.68*0.99 - 1.34*6/486 > 0.65', A('.68')*A('.99')-A('1.34')*6/486 > A('.65'))

# ---------------------------------------------------------------- ADDED
L = A('2736.86')
t = L.log()
W = L**7
cth = 1 + A(1)/36260
N = L.exp()        # N = e^L at the left end (ball arithmetic handles the size)
ok('Proposition 20: W = L0^7 > 20000', W > 20000)
# Lemma 15, step from T to psi: c_theta sqrtN + L + c_theta (sqrtN + N^(1/3) log_2 N) < 5 sqrtN L
lhs = cth*N.sqrt() + L + cth*(N.sqrt() + N**(A(1)/3)*L/A(2).log())
ok('Lemma 15: T -> psi cost per character < 5 sqrt(N) L at L0', lhs < 5*N.sqrt()*L)
# type I per character: psi(U) + (2UL + U psi(U)) sqrt(r)(1 + log r) <= 5 U^2 sqrt(r) L^2, with psi(U) < 2U, 1 + log r <= L, sqrt(r) >= 1
U = (L/10).exp()
ok('Lemma 15: 1 + log r <= 1 + 0.46 L <= L', 1 + A('.46')*L <= L)
ok('Lemma 15: type I factor (2U + (2UL + 2U^2) L)/(U^2 L^2) <= 5', (2*U + (2*U*L + 2*U*U)*L)/(U*U*L*L) <= 5)
ok('Lemma 15: psi(Y) <= c_theta(Y + sqrt(Y) log_2 Y) < 2Y for Y >= U - 1', cth*(1 + ((U-1).log()/A(2).log())/(U-1).sqrt()) < 2)
ok('Lemma 15: at most 2L blocks in m (0.8 L/log 2 + 1 <= 2L)', A('.8')*L/A(2).log() + 1 <= 2*L)
ok('Lemma 15: at most L blocks in r (0.46 L/log 2 + 1 <= L)', A('.46')*L/A(2).log() + 1 <= L)
ok('Lemma 15: 2 + log Y <= 2 + 0.9 L <= 1.01 L', 2 + A('.9')*L <= A('1.01')*L)
ok('Lemma 15: 2M(1 + log 2M)^3 <= 3 M L^3 for 2M <= 2N^0.9', 2*(1 + A(2).log() + A('.9')*L)**3 <= 3*L**3)
k = A('1.01')*A(6).sqrt()
ok('Lemma 15: 1.01 sqrt6 (sqrt2, 2 sqrt2 + 2, 4) <= (10, 20, 10)', k*A(2).sqrt() <= 10 and k*(2*A(2).sqrt()+2) <= 20 and k*4 <= 10)
ok('Lemma 15: 10*2*2.01 = 40.2 and 1 + 1 + 40.2 < 43 (exact rationals)', 10*2*F(201, 100) == F(402, 10) and 1 + 1 + F(402, 10) < 43)
# the Remark 16: Akbary-Hambrook Theorem 1.2 with c0 < 48.84, dyadic blocks R = 2^j W <= H, Q = 2R, relative to N/L^3
c0 = A('48.84')
ahsum = (8/W + 2*2*4*(A('.96')*L - L).exp()            # 4x term: sum 4N/R <= 8N/W ; 2x^(1/2)Q^2 term: sum 2 sqrtN 4R^2/R <= 16 sqrtN H
         + 6*A(2)**A('1.5')*(A(2).sqrt()/(A(2).sqrt()-1))*((A(2)/3 + A('.23'))*L - L).exp()   # 6x^(2/3)Q^(3/2)/R summed
         + 10*L*((A(5)/6)*L - L).exp())                  # 5x^(5/6)Q/R = 10 x^(5/6), at most L blocks
ah = c0*L**A('3.5')*ahsum*L**3 + 1                         # plus the T -> psi cost (less than N/L^3)
ok('Remark 16: Akbary-Hambrook route gives less than 9 N/L^3 at L0 (it decreases in L)', ah < 9)
# Lemma 17: prod_p (1 + 1/(p(p-1))) < e. The Euler product over the primes below 10^4 is computed directly, and the product over
# the remaining primes is at most exp(sum_{n > 10^4} 1/(n(n-1))) = exp(10^-4), since log(1 + x) <= x.
P17 = 10**4
isp = bytearray([1])*(P17 + 1)
isp[0] = isp[1] = 0
for i in range(2, int(P17**0.5) + 1):
    if isp[i]:
        isp[i*i::i] = bytearray(len(isp[i*i::i]))
prod17 = A(1)
for p in range(2, P17 + 1):
    if isp[p]:
        prod17 *= 1 + A(1)/(p*(p - 1))
up17 = prod17*(A(1)/P17).exp()
ok('Lemma 17: prod_p (1 + 1/(p(p-1))) <= prod_{p < 10^4} (1 + 1/(p(p-1))) * exp(10^-4) < e', up17 < A(1).exp())
z236 = A(2).zeta()*A(3).zeta()/A(6).zeta()
ok('Lemma 17: the closed form zeta(2)zeta(3)/zeta(6) lies in [prod_{p < 10^4}, prod_{p < 10^4} * exp(10^-4)]', prod17 < z236 and z236 < up17)
ok('Lemma 17: 1.3 * 43 < 60', A('1.3')*43 < 60)
# Proposition 20
ok('Proposition 20: levels N^0.45 >= z^2 and N^0.17 >= z (z = N^(1/6))', F(45, 100) >= F(1, 3) and F(17, 100) >= F(1, 6))
ok('(6): t values 2 <= 2.70/1.01 <= 3 and 0 < 1.02/1.01 <= 3', 2 <= x <= 3 and 0 < y <= 3)
ok('Proposition 20: 0.2861 + 0.17 = 0.4561 < 0.46', A('.2861') + A('.17') < A('.46'))
ok('Proposition 20: 2/(1 - 0.2861) < 3', 2/(1 - A('.2861')) < 3)
ok('Proposition 20: 0.21 N/L0 - L0 > 0', A('.21')*N/L - L > 0)
# Remark 23: c13 > 0.075 and the count with 13 small factors fails
ok('Remark 23: c13 > 0.075 and 0.68*0.99 - 3.6*3*c13 < 0', c[13] > F(75, 1000) and F(68, 100)*F(99, 100) - F(36, 10)*3*c[13] < 0)
# Lemma 21 and Proposition 22 at L = 10^14 (each quantity decreases in L)
L = A(10)**14
t = L.log()
W = L**7
ok('Lemma 21: 9.645908801*84 < 1000', A('9.645908801')*84 < 1000)
# Lemma 21(ii): the explicit formula of Appendix A with t = N, h = N/L^30 (N = e^L, carried by Arb's exponent)
N = L.exp()
h = N/L**30
ok('Lemma 21: hypotheses of Appendix A, t = N >= 16 and 3 <= h = N/L^30 <= t', N >= 16 and 3 <= h and h <= N)
ok('Lemma 21: trivial zeros, log(t + h) + 3.1 < 2L', (N + h).log() + A('3.1') < 2*L)
ok('Lemma 21: t + h <= 2N and log(2N) <= 2L', N + h <= 2*N and (2*N).log() <= 2*L)
# The two zero counts from (I12) (conductor r >= 2, T >= 5/7): N(u, chi) <= (u/pi) log(ru/(2 pi e)) + 0.298 log(ru) + 4.358.
# Divided by 2u log(ru), the right side is at most 1/(2 pi) + 0.149/u + 2.179/(u log(ru)), which decreases in u and in r, so the
# comparisons N(T0, chi) <= 2 T0 log(r T0) and N(u, chi) <= 2u log(ru) for all u >= T0 follow from the value at u = T0, r = 2.
T0 = L**70
ok('Lemma 21: T0 = L^70 >= 5/7, so (I12) applies at T0 and at every u >= T0', T0 >= A(5)/7)
rat12 = 1/(2*pi) + A('0.149')/T0 + A('2.179')/(T0*(2*T0).log())
ok('Lemma 21: (I12) gives N(T0, chi) <= 2 T0 log(r T0) and N(u, chi) <= 2u log(ru) for u >= T0 (ratio < 1)', rat12 < 1)
ok('Lemma 21: 4 L^73 L^-110 < L^-30 (low zeros, given N^Delta > L^110)', 4*L**73 < L**80)
ok('Lemma 21: 2(1 + L^-30)^2 + 5 <= 10 (|W(rho)| <= 10 N L^30/gamma^2 for N >= 1)', 2*(1 + L**(-30))**2 + 5 <= 10)
# |T(chi)|/N < 2L/N + 2/L^30 + (1/L^30 + 1/N) log(2N) + 5 L/sqrt(N); with N = e^L these are bounded via log(2N) <= 2L
ok('Lemma 21: 2/L^30 + 2L/L^30 + 2L e^{-L} + 5L e^{-L/2} + 2L e^{-L} < L^-20', 2/L**30 + 2*L/L**30 + 4*L*(-L).exp() + 5*L*(-L/2).exp() < L**(-20))
ok('Proposition 22: theta(20000) < c_theta * 20000 < 20001', cth*20000 < 20001)
ok('Proposition 22, remainders: 60/L^2 + 1.3 L^8/L^20 < 61/L^2', 60/L**2 + A('1.3')*L**8/L**20 < 61/L**2)
ok('Proposition 22: (I2) modulo 3: 1 - 2/(840 L) - (c_theta e^{-L/2} + L e^{-L} + log 3/e^L) > 0.99', 1 - 2/(840*L) - (cth*(-L/2).exp() + L*(-L).exp() + A(3).log()*(-L).exp()) > A('.99'))
ok('Proposition 22: 2L/(L - 42 log L) < 3 and phi(v^6) >= 3^5*2 = 486', 2*L/(L - 42*t) < 3 and 3**5*2 == 486)
ok('Proposition 22: 0.65*(3/(2L)) - 122/L^2 - L e^{-L} > 0', A('.65')*3/(2*L) - 122/L**2 - L*(-L).exp() > 0)
ok('Proposition 20: an odd n > 1 prime to 1155 is at least 13, and Proposition 22: an odd n > 1 is at least 3',
   min(n for n in range(3, 100, 2) if gcd(n, 1155) == 1) == 13 and min(range(3, 100, 2)) == 3)
ok('Proposition 22: V\' <= V_* (v\'-1)/(v\'-2) <= 2 V_* for primes v\' >= 3', all(F(v - 1, v - 2) <= 2 for v in range(3, 100)))
ok('Lemma 21: max(q, q|Im s|, 10) <= L^84 needs 10 <= L^84', 10 <= L**84)

# Remark 23: the values it quotes for the conditions (eq:C3) of Lemma 6 and (eq:C4) of Lemma 8, recomputed as two-sided enclosures.
# S'(X) = log log X + B + D(log X) - sigma_11, R*_j from n R*_n = S' R*_{n-1} + sum_{k=2}^n P13(k) R*_{n-k}, P13(k) = sum_{p>=13} p^-k,
# A_a = sum_{p>=13} a log p/p^a. The prime sums are exact up to P, and the tails are enclosed by theta(t) < c_theta t (I3):
# 0 <= sum_{p>P} log p/p^s <= s c_theta P^(1-s)/(s-1), and sum_{p>P} p^-s is at most that divided by log P. Mertens' constant is
# B = gamma + sum_p (log(1 - 1/p) + 1/p), the terms with p > P lying in [-1/(2p(p-1)), 0], whose sum is at least -c_theta/((P-1) log P).
PB = 10**6
isq = bytearray([1])*(PB + 1)
isq[0] = isq[1] = 0
for i in range(2, int(PB**0.5) + 1):
    if isq[i]:
        isq[i*i::i] = bytearray(len(isq[i*i::i]))
PRB = [p for p in range(2, PB + 1) if isq[p]]
LOGPB = [A(p).log() for p in PRB]
s11 = sum(A(1)/p for p in [2, 3, 5, 7, 11])
Bsum = g + sum((1 - A(1)/p).log() + A(1)/p for p in PRB)
Benc = (Bsum - cth/((PB - 1)*A(PB).log())).union(Bsum)
ok('Remark 23: Mertens constant enclosed, 0.2614971 < B < 0.2614973', Benc > A('.2614971') and Benc < A('.2614973'))
KM = 1067
P13 = [A(0), A(0)]
AA = [A(0), A(0)]
for k in range(2, KM + 1):
    P = 10**6 if k <= 4 else (10**4 if k <= 30 else 1000)
    sp, sa = A(0), A(0)
    for p, lp in zip(PRB, LOGPB):
        if p > P:
            break
        if p >= 13:
            q = A(p)**(-k)
            sp += q
            sa += lp*q
    tl = k*cth*A(P)**(1 - k)/(k - 1)
    P13.append(sp.union(sp + tl/A(P).log()))
    AA.append((k*sa).union(k*(sa + tl)))
Llow = A(4*10**18).log()

def c3(LXs, K, delta):
    """the left side of (eq:C3) at X = exp(LXs) and its sum over k, as enclosures"""
    LX = A(LXs)
    km = int((LX/A(13).log()).floor().unique_fmpz())
    assert km*A(13).log() <= LX and (km + 1)*A(13).log() > LX and km <= KM
    S = LX.log() + Benc + D(LX) - s11
    R = [A(1)]
    for n in range(1, km + 1):
        R.append((S*R[n - 1] + sum(P13[k]*R[n - k] for k in range(2, n + 1)))/n)
    tot = sum(cth*R[k - 1] + sum(AA[a]*R[k - a] for a in range(2, k + 1)) for k in range(K + 1, km + 1))
    return Llow*(-delta*Llow).exp() + tot/(1 - delta), tot, R, km

G0 = 135*(A(1)/480 - 1/(840*(A(4*10**18) - 2).log()))
rhs3 = G0*(1 - A(10)**-18) - A(10)**-18
v18, _, _, _ = c3('1800', 18, A(1)/5)
ok('Remark 23 (the same code): Lemma 7 at (e^1800, 18) gives %s < 0.209801' % v18.str(7, radius=False), v18 < A('.209801'))
v17, _, _, _ = c3('1800', 17, A(1)/5)
ok('Remark 23: (eq:C3) at (e^1800, 17), delta = 1/5: left side in %s, more than 0.5646' % v17.str(7, radius=False),
   v17 > A('.5646') and v17 < A('.5649'))
vX, totX, RX, kmX = c3('2736.86', 18, A(1)/5)
ok('Remark 23: (eq:C3) at (exp(2736.86), 18), delta = 1/5: left side in %s, more than 0.628287' % vX.str(7, radius=False),
   vX > A('.628287') and vX < A('.6286'))
ok('Remark 23: there the sum over k, before (1 - delta)^-1, is %s > 0.4961' % totX.str(7, radius=False), totX > A('.4961'))
ok('Remark 23: from the bound 0.628287, (4/5)(0.628287 - L_low e^{-L_low/5}) > 0.4961', A(4)/5*(A('.628287') - Llow*(-Llow/5).exp()) > A('.4961'))
ok('Remark 23: 0.4961 > G_0 >= G_0(1 - 10^-18) - 10^-18, so (eq:C3) fails at exp(2736.86), K = 18, for every delta', A('.4961') > G0 and G0 >= rhs3)
# (eq:C4) at K = 17, Y_i = e^1800, X = exp(2736.86), delta = delta_2 = 0.02 (the R*_j are those of X = exp(2736.86))
Yb = A(8*10**9)
lY, Li, dd = Yb.log(), A(1800), A('.02')
epsY = A(480)/(840*lY)
Wsum = sum((cth*(1 + lY)*RX[k - 2] + sum(AA[a]*RX[k - 1 - a] for a in range(2, k)))/(Li - lY) for k in range(18, kmX + 1))
lhs4 = A(480)/135*(Li*(-dd*Li).exp() + 2*A('1.5').zeta()*Li*(-dd*Li/2).exp() + cth/(1 - 2*dd)*Wsum) \
    + (1 + epsY)/(1 - 2*dd)*sum(RX[k - 1] for k in range(18, kmX + 1))
rhs4 = (1 - A(480)/(840*(A(4*10**18) - 2).log()))*(1 - A(10)**-18) - A(480)/135*A(10)**-18
ok('Remark 23: (eq:C4) at K = 17: left side in %s, about 1.07 and above the right side %s' % (lhs4.str(7, radius=False), rhs4.str(9, radius=False)),
   lhs4 > A('1.07') and lhs4 < A('1.08') and lhs4 > rhs4)
print('check_a.py: all %d checks passed' % n_checks)
