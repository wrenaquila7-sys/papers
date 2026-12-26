"""check_b.py: second, separately written implementation of the numerical checks of Section 5 (the range log N >= 2736.86).

Each check derives what the corresponding step needs and evaluates it in 256-bit ball arithmetic (python-flint), printing the
value (the zeta values of the block on Remark 23 at 1024 bits). The recurrence of Lemma 19 is evaluated in exact rationals (fmpq).
The checks of Lemma 15 are also evaluated on a grid of points from L0 = 2736.86 to e^32.72, although each is monotone in L. The tail
checks are made at L = 10^14 and at L = e^32.72. A failed check raises AssertionError.
The block marked ADDED was appended when the paper was assembled, to cover statements of Section 5 that the first part does not
check: among them the bound of Remark 16, summed exactly over the dyadic blocks (also on the grid) with c0 computed from the
formula of Akbary and Hambrook, the two zero counts taken from (I12) in Lemma 21, the tail checks with every term kept (the first
part drops terms in sqrt(N), L and 1, which are negligible), and the values that Remark 23 quotes for the conditions of Lemmas 6
and 8 of Section 3, recomputed from the zeta function and power series. check_a.py is the first implementation.
Run: python3 check_b.py   (python-flint 0.9.0; a few seconds)
"""
from flint import arb, ctx, fmpq
ctx.prec = 256
ctx.threads = 1
A = arb
g = A.const_euler()
pi = A.pi()
log = lambda x: A(x).log()
exp = lambda x: A(x).exp()
D = lambda l: 1/(10*l*l) + 4/(15*l**3)
cth = 1 + A(1)/36260
count = [0]


def chk(name, cond, val=None):
    assert cond, name
    count[0] += 1
    print("OK  %-66s %s" % (name, "" if val is None else val.str(12, radius=False)))


L0 = A(273686)/100
Lb = exp(A('32.72'))
print("L0 =", L0.str(10), " Lb = e^32.72 =", Lb.str(15))

# ---- Lemma 15 (mean value bound) ----
def sec1(L):
    out = {}
    # T -> psi per character costs < 5 sqrt(N) L; summed: 5 H sqrt(N) L <= N/L^3  <=>  5 L^4 e^{-0.04 L} < 1
    out['a_total'] = 5*L**4*exp(-L/25)
    # type I per character: psi(U) + U*2L*sqrt(r)(1+log r) + U*psi(U)*sqrt(r)(1+log r), psi(U) < 2U, 1 + log r <= 1 + 0.46 L
    U = exp(L/10)
    out['b_perchar'] = (2*U + 2*U*L*(1+A('0.46')*L) + 2*U*U*(1+A('0.46')*L))/(U*U*L*L)   # must be <= 5 (sqrt r >= 1)
    # total 5 U^2 L^2 H^{3/2} <= N/L^3  <=>  5 L^5 e^{-0.11 L} < 1
    out['b_total'] = 5*L**5*exp(-11*L/100)
    # 2 + log Y <= 1.01 L with log Y <= 0.9 L
    out['c_freq'] = (2 + A('0.9')*L)/L       # <= 1.01
    # sum tau^2 <= 2M(1+log 2M)^3 <= 3 M L^3 with log 2M <= log 2 + 0.9 L
    out['c_tau'] = 2*(1 + log(2) + A('0.9')*L)**3/(3*L**3)   # <= 1
    # number of m-blocks <= 0.8L/log2 + 1 <= 2L ; r-blocks <= 0.46L/log2 + 1 <= L
    out['c_mblocks'] = (A('0.8')*L/log(2) + 1)/(2*L)
    out['c_Rblocks'] = (A('0.46')*L/log(2) + 1)/L
    # sum over r-blocks: 2/W + 2 L N^-0.05 + 2 N^-0.04 <= 2.01/W  <=>  W(2L e^{-L/20} + 2 e^{-L/25}) <= 0.01
    W = L**7
    out['c_Rsum'] = W*(2*L*exp(-L/20) + 2*exp(-L/25))
    return out

blk = [A(101)/100*A(6).sqrt()*A(2).sqrt(), A(101)/100*A(6).sqrt()*(2*A(2).sqrt()+2), A(101)/100*A(6).sqrt()*4]
chk("Lemma 15: bilinear constant 1.01*sqrt12 <= 10", blk[0] <= 10, blk[0])
chk("Lemma 15: bilinear constant 1.01*sqrt6*(2sqrt2+2) <= 20", blk[1] <= 20, blk[1])
chk("Lemma 15: bilinear constant 1.01*sqrt6*4 <= 10", blk[2] <= 10, blk[2])
s = sec1(L0)
chk("Lemma 15: 5 L^4 e^{-L/25} < 1 at L0", s['a_total'] < 1, s['a_total'])
chk("Lemma 15: type I factor per character <= 5 at L0", s['b_perchar'] <= 5, s['b_perchar'])
chk("Lemma 15: 5 L^5 e^{-0.11L} < 1 at L0", s['b_total'] < 1, s['b_total'])
chk("Lemma 15: (2+0.9L)/L <= 1.01 at L0", s['c_freq'] <= A('1.01'), s['c_freq'])
chk("Lemma 15: 2(1+log2+0.9L)^3/(3L^3) <= 1 at L0", s['c_tau'] <= 1, s['c_tau'])
chk("Lemma 15: m-blocks <= 2L", s['c_mblocks'] <= 1, s['c_mblocks'])
chk("Lemma 15: r-blocks <= L", s['c_Rblocks'] <= 1, s['c_Rblocks'])
chk("Lemma 15: W(2L e^-L/20 + 2 e^-L/25) <= 0.01 at L0", s['c_Rsum'] <= A('0.01'), s['c_Rsum'])
tot1 = 1 + 1 + 10*2*A('2.01')
chk("Lemma 15: total 1 + 1 + 10*2*2.01 = 42.2 < 43", tot1 < 43, tot1)
grid = [L0] + [exp(A(x)/100) for x in range(792, 3273, 25)] + [Lb]
for L in grid:
    s = sec1(L)
    assert s['a_total'] < 1 and s['b_perchar'] <= 5 and s['b_total'] < 1 and s['c_freq'] <= A('1.01') and s['c_tau'] <= 1
    assert s['c_mblocks'] <= 1 and s['c_Rblocks'] <= 1 and s['c_Rsum'] <= A('0.01')
chk("Lemma 15: all of the above on a %d-point grid L0..e^32.72" % len(grid), True)

# ---- Lemma 17 (base modulus) ----
z2z3z6 = A(2).zeta()*A(3).zeta()/A(6).zeta()
chk("Lemma 17: prod_p(1+1/(p(p-1))) = zeta2 zeta3/zeta6 < e", z2z3z6 < exp(1), z2z3z6)
mult = exp(1)*(1/L0 + A('0.46'))
chk("Lemma 17: e*(1/L+0.46) < 1.3 at L0 (decreasing in L)", mult < A('1.3'), mult)
chk("Lemma 17: 1.3*43 = 55.9 < 60", A('1.3')*43 < 60, A('1.3')*43)

# ---- Lemma 18 (product hypothesis) and (6) ----
u = A(20000)
pb = 2*D(log(u)) + 1/u + 2/(u-2)
chk("Lemma 18: 2D(log u) + 1/u + 2/(u-2) < log(1.01) at u=20000", pb < log(A('1.01')), pb)
t_low = A(270)/101; t_up = A(102)/101
f_low = 2*exp(g)*log(t_low-1)/t_low
F_up = 2*exp(g)/t_up
F_45 = 2*exp(g)/t_low
chk("(6): f(2.70/1.01) > 0.68 (2<=t<=4 branch)", f_low > A('0.68'), f_low)
chk("(6): F(1.02/1.01) < 3.6 (t<=3 branch)", F_up < A('3.6'), F_up)
chk("(6): F(2.70/1.01) < 1.34", F_45 < A('1.34'), F_45)
chk("(6): t values in the branch ranges", (t_low >= 2) and (t_low <= 3) and (t_up > 0) and (t_up <= 3))

# ---- Lemma 19 and Proposition 20 (2736.86 <= log N <= e^32.72) ----
Vl = 42*log(L0)/A('1.01')
chk("Proposition 20: V*L >= 42 log L/1.01 > 320 at L0 (increasing)", Vl > 320, Vl)
chk("Proposition 20: levels N^.45 >= z^2=N^(1/3), N^.17 >= z=N^(1/6)", (A('0.45') >= A(1)/3) and (A('0.17') >= A(1)/6))
mass = 1 - 480/(840*L0) - 480*(2*exp(-L0/2) + L0*exp(-L0))
chk("Proposition 20: Theta(1155,a) >= (1 - 480/(840L) - 480(2/sqrtN + L/N)) N/480 > 0.99 N/480", mass > A('0.99'), mass)
chk("Proposition 20: 1155 N^.45 < N^.46: log1155 < L/100", log(1155) < L0/100, log(1155)/L0)
lb = (log(1155) + 98*log(L0))/L0
chk("Proposition 20: (log1155 + 98 log L)/L < 0.2861 at L0 (decreasing)", lb < A('0.2861'), lb)
chk("Proposition 20: b N^.17 < H: 0.2861 + 0.17 < 0.46", A('0.2861') + A('0.17') < A('0.46'))
bt = 2/(1 - A('0.2861'))
chk("Proposition 20: Brun-Titchmarsh factor 2/(1-0.2861) < 3", bt < 3, bt)
pr47 = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
Bm = g + sum(log(1 - A(1)/p) + A(1)/p for p in pr47)
chk("Mertens' constant B < 0.264 (truncation at 47 is an upper bound)", Bm < A('0.264'), Bm)
s11 = sum(A(1)/p for p in [2,3,5,7,11])
B1 = log(7*A('32.72')) + A('0.264') + D(7*log(L0)) - s11 + A(1)/12
chk("Lemma 19: b_1 bound < 4.52 (log W >= 7 log L0 > 55)", B1 < A('4.52'), B1)
Bj = [None, fmpq(113, 25)] + [fmpq(1, 12**j) + fmpq(1, (j-1)*12**(j-1)) for j in range(2, 20)]
c = [fmpq(1)]
for n in range(1, 20):
    c.append(sum(Bj[j]*c[n-j] for j in range(1, n+1))/n)
print("    c_n (B1=4.52):", ", ".join("c%d=%.6f" % (n, float(c[n].p)/float(c[n].q)) for n in (11,12,13,14,15)))
chk("Lemma 19: c14 < 0.026 (exact rational)", c[14] < fmpq(26, 1000), A(c[14]))
lhs5 = A('0.68')*A('0.99') - A('3.6')*3*A('0.026')
chk("Proposition 20: 0.68*0.99 - 3.6*3*0.026 > 0.39", lhs5 > A('0.39'), lhs5)
fin = A('0.39')*320/480 - 120/L0
chk("Proposition 20: 0.39*320/480 - 120/L > 0.21 at L0 (increasing)", fin > A('0.21'), fin)
chk("Proposition 20: 0.21 N/L - L > 0 at L0", A('0.21')/L0 - L0*exp(-L0) > 0)

# ---- Lemma 21 and Proposition 22 (the tail, L >= e^32.72 > 10^14) ----
for L in [A(10)**14, Lb]:
    tL = log(L)
    chk("Proposition 22: 20001 + 42 log L < L/100  [L=%s]" % L.str(5), 20001 + 42*tL < L/100)
    chk("Lemma 21: 9.645908801*84 < 1000", A('9.645908801')*84 < 1000, A('9.645908801')*84)
    chk("Lemma 21: L/(1000 log L) > 110 log L  (so N^Delta > L^110)", L/(1000*tL) > 110*tL, L/(1000*tL) - 110*tL)
    chk("Lemma 21: zero count 2T0 log(rT0) <= 154 L^70 log L <= L^72", 154*tL < L**2)
    chk("Lemma 21: low zeros total 4 N L^73 L^-110 < N/L^30", 4*L**73*L**(-110) < L**(-30))
    chk("Lemma 21: high zeros 40(77 log L+1)/L^40 < 1/L^30", 40*(77*tL+1) < L**10)
    # |T(chi)| <= 2L + 2N/L^30 + (N/L^30+1) log(2N) + 5 sqrtN L < N/L^20 ; ratio to N (sqrtN, L terms negligible):
    rat = 2*L**(-30) + (L**(-30))*(L+log(2))*A('1.0001') + 2*L**(-29)   # generous
    chk("Lemma 21(ii): |T(chi)|/N <= ~L^-29 < L^-20", rat < L**(-20), rat)
    chk("Proposition 22: remainders 60/L^2 + 1.3 L^8/L^20 < 61/L^2", 60/L**2 + A('1.3')*L**8/L**20 < 61/L**2)
    Vinv = exp(Bm + 1 + D(L/6))
    chk("Proposition 22: V*^-1 <= e^{B+1+D(log z)} log z < 4 log z", Vinv < 4, Vinv)
    bt5 = 2/(1 - 42*tL/L)
    chk("Proposition 22: Brun-Titchmarsh for v^6: 2/(1-42 log L/L) < 3", bt5 < 3, bt5)
    m3 = 1 - 2/(840*L)   # two classes mod 3 from (I2), minus sqrtN, L terms (negligible)
    chk("Proposition 22: mass of all N-p > 0.99 N", m3 > A('0.99'), m3)
    fin5 = A('0.68')*A('0.99') - A('1.34')*2*3/486
    chk("Proposition 22: 0.68*0.99 - 1.34*2*3/486 > 0.65", fin5 > A('0.65'), fin5)
    chk("Proposition 22: phi(v^6) >= 3^5*2 = 486", A(3**5*2) == 486)
    chk("Proposition 22: 0.65*(1.5/L) - 122/L^2 > 0", A('0.65')*A('1.5')/L - 122/L**2 > 0)

# ---- ADDED ----
W0 = L0**7
chk("Proposition 20: W = L0^7 > 20000 (and log W > 55)", W0 > 20000 and 7*log(L0) > 55, W0)
# Lemma 15, T -> psi per character, relative to sqrt(N) L: c_theta(2 + N^(-1/6) log_2 N)/L + sqrt(N)^-1 < 5
per = (cth*(2 + exp(-L0/6)*L0/log(2)))/L0 + exp(-L0/2)
chk("Lemma 15: T -> psi per character / (sqrt(N) L) < 5 at L0", per < 5, per)
chk("Lemma 15: 1 + log r <= 1 + 0.46 L <= L for r <= H", 1 + A('0.46')*L0 <= L0)
Y0 = exp(L0/10) - 1
chk("Lemma 15: psi(Y) <= c_theta (Y + sqrt(Y) log_2 Y) < 2Y for Y >= U - 1", cth*(1 + log(Y0)/log(2)/Y0.sqrt()) < 2)
chk("Lemma 19: 0.025736 < c14 < 0.025737 (exact rational)", fmpq(25736, 10**6) < c[14] < fmpq(25737, 10**6), A(c[14]))
chk("Remark 23: c13 > 0.075 and 0.68*0.99 - 3.6*3*c13 < 0", c[13] > fmpq(75, 1000) and fmpq(68, 100)*fmpq(99, 100) - fmpq(36, 10)*3*c[13] < 0, A(c[13]))
for L in [A(10)**14, Lb]:
    chk("Lemma 21: |W(rho)| constant 2(1+L^-30)^2 + 5 <= 10", 2*(1 + L**(-30))**2 + 5 <= 10)
chk("Lemma 21: e^32.72 > 10^14", Lb > A(10)**14)
chk("Proposition 22: log of the product of the primes below 20000 <= c_theta * 20000 < 20001", cth*20000 < 20001, cth*20000)

# Remark 16: Theorem 1.2 of Akbary and Hambrook, with x = N and Q = 2R on each block R <= r < 2R, where 1/phi(r) <= (r/phi(r))/R.
# c0 is computed from its defining formula there. That formula has the factor A0^(1/2), A0 = psi(113)/113 = 1.0388205..., which
# they round up to 1.03883. With 1.03883 the formula gives their printed value 48.83236..., an upper bound for c0, used below.
from math import lcm
l113 = 1
for n in range(2, 114):
    l113 = lcm(l113, n)
A0_113 = log(l113)/113          # psi(113) = log lcm(1, ..., 113)
c0 = 2**A('6.5')/(9*pi*log(2))*(A(1)/3 + 3/(2*log(2)))*((2 + log(log(2)/log(A(4)/3)))/log(2))*A('1.03883').sqrt()
chk("Remark 16: psi(113)/113 < 1.03883, and c0 with A0 = 1.03883 is in (48.83236, 48.83237), below 48.84",
    A0_113 < A('1.03883') and c0 > A('48.83236') and c0 < A('48.83237') and c0 < A('48.84'), c0)
def ah_blocks(L):
    """The blocks R_j = 2^j W, j = 0..J, with 2^J W <= H < 2^(J+1) W, cover [W, H]. Summed exactly over the blocks, Theorem 1.2 gives
    c0 L^(7/2) [4 sum 1/R + 8 N^(-1/2) sum R + 6 2^(3/2) N^(-1/3) sum R^(1/2) + 10 N^(-1/6) (J + 1)] N, returned here in units of N/L^3,
    plus 1 for replacing T(chi) by psi(N, chi)."""
    W = L**7
    J = int(((A('0.46')*L - 7*log(L))/log(2)).floor().unique_fmpz())
    assert J*log(2) + 7*log(L) <= A('0.46')*L and (J + 1)*log(2) + 7*log(L) > A('0.46')*L
    s_inv = (2 - A(2)**(-J))/W
    s_lin = W*(A(2)**(J + 1) - 1)
    s_sqrt = W.sqrt()*(A(2)**(A(J + 1)/2) - 1)/(A(2).sqrt() - 1)
    rel = 4*s_inv + 8*s_lin*exp(-L/2) + 6*A(2)**A('1.5')*s_sqrt*exp(-L/3) + 10*(J + 1)*exp(-L/6)
    return c0*L**A('3.5')*rel*L**3 + 1
ah0 = ah_blocks(L0)
chk("Remark 16: Akbary-Hambrook on the blocks, summed exactly: < 9 N/L^3 at L0", ah0 < 9, ah0)
assert all(ah_blocks(L) < 9 for L in grid)
chk("Remark 16: the same < 9 on the %d-point grid L0..e^32.72" % len(grid), True)
# For every L >= L0: sum 1/R <= 2/W, sum R <= 2H, sum R^(1/2) <= H^(1/2)/(1 - 2^(-1/2)) and J + 1 <= L give the bound
# c0 L^(13/2) (8/W + 16 e^(-0.04L) + 6 2^(3/2) e^(-(1/3-0.23)L)/(1 - 2^(-1/2)) + 10 L e^(-L/6)) + 1, whose terms decrease for L >= L0.
ahc = c0*L0**A('6.5')*(8/L0**7 + 16*exp(-L0/25) + 6*A(2)**A('1.5')/(1 - A(2)**A('-0.5'))*exp(-(A(1)/3 - A('0.23'))*L0)
                       + 10*L0*exp(-L0/6)) + 1
chk("Remark 16: closed form at L0 < 9, above the exact block sum, terms decreasing (L0 > 6.5/0.04, 6.5/(1/3-0.23), 7.5*6)",
    ahc < 9 and ah0 <= ahc and L0 > A('6.5')/A('0.04') and L0 > A('6.5')/(A(1)/3 - A('0.23')) and L0 > A('7.5')*6, ahc)

# Lemma 19 as printed (with D(55)), and W < z in Proposition 20
B1p = log(7*A('32.72')) + A('0.264') + D(A(55)) - s11 + A(1)/12
chk("Lemma 19: b_1 bound as printed: log(7*32.72) + 0.264 + D(55) - sigma_11 + 1/12 < 4.52", B1p < A('4.52'), B1p)
chk("Proposition 20: W < z, 7 log L < L/6 at L0 (and beyond)", 7*log(L0) < L0/6)

# Lemma 21(ii) and Proposition 22 with every term (the checks above drop the terms in sqrt(N), L and 1, which are negligible)
for L in [A(10)**14, Lb]:
    T0 = L**70
    lr = log(2*T0)
    # (I12): g(r, u) = 2u log(ru) - [(u/pi) log(ru/(2 pi e)) + 0.298 log(ru) + 4.358] increases in r and in u for r >= 2, u >= T0:
    # dg/dr = ((2 - 1/pi)u - 0.298)/r and dg/du = (2 - 1/pi)(log(ru) + 1) + log(2 pi e)/pi - 0.298/u
    g12 = 2*T0*lr - (T0/pi*(lr - log(2*pi) - 1) + A('0.298')*lr + A('4.358'))
    mono = (2 - 1/pi)*T0 > A('0.298') and (2 - 1/pi)*(lr + 1) + (log(2*pi) + 1)/pi > A('0.298')/T0
    chk("Lemma 21: (I12) at T0 = L^70 >= 5/7: N(T0, chi) <= 2T0 log(rT0) and N(u, chi) <= 2u log(ru), u >= T0 [L=%s]" % L.str(5, radius=False),
        T0 >= A(5)/7 and mono and g12 > 0, g12/(2*T0*lr))
    chk("Lemma 21: Appendix A hypotheses t = N >= 16, 3 <= h = N/L^30 <= t", L >= log(16) and L - 30*log(L) >= log(3) and L**30 >= 1)
    chk("Lemma 21: trivial zeros log(t + h) + 3.1 = L + log(1 + L^-30) + 3.1 < 2L", L + log(1 + L**(-30)) + A('3.1') < 2*L)
    chk("Lemma 21: t + h <= 2N and log(2N) = L + log 2 <= 2L", 1 + L**(-30) <= 2 and L + log(2) <= 2*L)
    tot = 2*L*exp(-L) + 2*L**(-30) + (L**(-30) + exp(-L))*(L + log(2)) + 5*L*exp(-L/2)
    chk("Lemma 21(ii): (2L + 2N/L^30 + (N/L^30 + 1) log(2N) + 5 sqrt(N) L)/N < L^-20", tot < L**(-20), tot*L**20)
    m3f = 1 - 2/(840*L) - cth*exp(-L/2) - L*exp(-L)
    chk("Proposition 22: X >= N - 2N/(840L) - c_theta sqrt(N) - L > 0.99 N", m3f > A('0.99'), m3f)
    f22 = A('0.65')*3/(2*L) - 122/L**2 - L*exp(-L)
    chk("Proposition 22: 0.65 N V_* - 122 N/L^2 - L > 0 with V_* > 3/(2L)", f22 > 0, f22*L)
chk("Proposition 20: the least odd n > 1 prime to 1155 is 13 (3, 5, 7, 9, 11 are not), Proposition 22: odd n > 1 means n >= 3",
    all(1155 % n == 0 or 1155 % 3 == 0 and n % 3 == 0 for n in (3, 5, 7, 9, 11)) and 1155 % 13 != 0)
chk("Proposition 22: (v'-1)/(v'-2) <= 2 for v' >= 3 (it decreases in v')", fmpq(3 - 1, 3 - 2) <= 2)
chk("Lemma 21: 10 <= L^84 in max(q, q|Im s|, 10) <= L^84", 10 <= A(10)**(14*84))

# ---- Remark 23: the values it quotes for (eq:C3) of Lemma 6 and (eq:C4) of Lemma 8 (Section 3), recomputed as enclosures ----
# Mertens' constant and the prime sums with exponent m <= 60 come from the zeta function, at 1024 bits:
#   P(m) = sum_p p^-m = sum_{k>=1} mu(k) log zeta(km)/k,   sum_p log p p^-m = -sum_{k>=1} mu(k) zeta'(km)/zeta(km),
#   B = gamma - sum_{m>=2} P(m)/m.
# The series in k stop at k0 = 420//m. Their remainders are at most 4*2^(-(k0+1)m) and 6*2^(-(k0+1)m), because for t >= 3
# 0 <= log zeta(t) <= zeta(t) - 1 <= 2*2^-t and |zeta'/zeta(t)| <= sum_{n>=2} log n n^-t <= 3*2^-t. The sum over m stops at 420, with
# remainder at most sum_{m>420} 2*2^-m/m (P(m) <= 2*2^-m for m >= 3). For m > 60 the sums over 13 <= p < 1000 are exact and the
# tail is bounded by the integers n >= 1000. R*_j are the coefficients of the power series exp(z S'(X) + sum_m P13(m) z^m/m), and
# the sums over a are the coefficients of its product with sum_a A_a z^a (arb_series, with the series cap raised and lengths asserted).
from flint import arb_series
ctx.prec = 1024
def mobius(k):
    r, n, p = 1, k, 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r = -r
        p += 1
    return -r if n > 1 else r
def prime_zeta(m):
    """(sum_p p^-m, sum_p log p p^-m) for m >= 2, as balls"""
    k0 = 420//m
    s1, s2 = A(0), A(0)
    for k in range(1, k0 + 1):
        mk = mobius(k)
        if mk:
            zs = arb_series([A(k*m), 1], prec=2).zeta()
            s1 += mk*zs[0].log()/k
            s2 -= mk*zs[1]/zs[0]
    e = A(2)**(-(k0 + 1)*m)
    return s1 + A(0, 4*e), s2 + A(0, 6*e)
PZ = {m: prime_zeta(m) for m in range(2, 421)}
Bz = g - sum(PZ[m][0]/m for m in range(2, 421)) + A(0, A(2)**-419/421)
SMALLP = [2, 3, 5, 7, 11]
KM = 1067
P13b, A13b = [A(0), A(0)], [A(0), A(0)]
pr1000 = [p for p in range(13, 1000) if all(p % d for d in range(2, int(p**0.5) + 1))]
for m in range(2, KM + 1):
    if m <= 60:
        P13b.append(PZ[m][0] - sum(A(p)**(-m) for p in SMALLP))
        A13b.append(m*(PZ[m][1] - sum(log(p)*A(p)**(-m) for p in SMALLP)))
    else:
        t1 = A(1000)**(-m) + A(1000)**(1 - m)/(m - 1)
        t2 = log(1000)*A(1000)**(-m) + A(1000)**(1 - m)*(log(1000)/(m - 1) + A(1)/(m - 1)**2)
        P13b.append(sum(A(p)**(-m) for p in pr1000) + A(0, t1))
        A13b.append(m*(sum(log(p)*A(p)**(-m) for p in pr1000) + A(0, t2)))
chk("Remark 23: Mertens' constant from the zeta function, 0.26149721284 < B < 0.26149721285", Bz > A('0.26149721284') and Bz < A('0.26149721285'), Bz)
ctx.prec = 256
ctx.cap = KM + 10
Lq = log(4*10**18)
def eqC3(LXs, K, delta):
    """left side of (eq:C3) at X = exp(LXs), its sum over k, and the series R*"""
    LX = A(LXs)
    km = int((LX/log(13)).floor().unique_fmpz())
    assert km*log(13) <= LX < (km + 1)*log(13) and km <= KM
    Sx = log(LX) + Bz + D(LX) - s11
    R = arb_series([A(0), Sx] + [P13b[m]/m for m in range(2, km + 1)], prec=km + 1).exp()
    AR = arb_series([A(0), A(0)] + [A13b[a] for a in range(2, km + 1)], prec=km + 1)*R
    assert R.length() == km + 1 and AR.length() == km + 1
    ksum = sum(cth*R[k - 1] + AR[k] for k in range(K + 1, km + 1))
    return Lq*exp(-delta*Lq) + ksum/(1 - delta), ksum, R, AR, km
G0b = 135*(A(1)/480 - 1/(840*log(4*10**18 - 2)))
r18 = eqC3('1800', 18, A('0.2'))[0]
chk("Remark 23 (the same code): Lemma 7's row (e^1800, 18) < 0.209801", r18 < A('0.209801'), r18)
r17 = eqC3('1800', 17, A('0.2'))[0]
chk("Remark 23: (eq:C3) at (e^1800, 17), delta = 1/5, exceeds 0.5646", r17 > A('0.5646') and r17 < A('0.5649'), r17)
rX, ksX, RX, ARX, kmX = eqC3('2736.86', 18, A('0.2'))
chk("Remark 23: (eq:C3) at (exp(2736.86), 18), delta = 1/5, exceeds 0.628287", rX > A('0.628287') and rX < A('0.6286'), rX)
chk("Remark 23: the sum over k there (without the factor (1 - delta)^-1) exceeds 0.4961", ksX > A('0.4961'), ksX)
d4961 = A('0.8')*(A('0.628287') - Lq*exp(-Lq/5))
chk("Remark 23: (1 - 1/5)(0.628287 - L_low e^{-L_low/5}) > 0.4961", d4961 > A('0.4961'), d4961)
chk("Remark 23: 0.4961 > G_0 > G_0(1 - 10^-18) - 10^-18", A('0.4961') > G0b and G0b > G0b*(1 - A(10)**-18) - A(10)**-18, G0b)
# (eq:C4) at K = 17: Y_i = e^1800, X = exp(2736.86), delta = delta_2 = 0.02, Y = 8*10^9
lY = log(8*10**9)
W4 = sum((cth*(1 + lY)*RX[k - 2] + ARX[k - 1])/(1800 - lY) for k in range(18, kmX + 1))
c4 = 480*(1800*exp(-A('0.02')*1800) + 2*A('1.5').zeta()*1800*exp(-A('0.01')*1800) + cth*W4/A('0.96'))/135 \
    + (1 + 480/(840*lY))*sum(RX[k - 1] for k in range(18, kmX + 1))/A('0.96')
t4 = (1 - 480/(840*log(4*10**18 - 2)))*(1 - A(10)**-18) - 480*A(10)**-18/135
chk("Remark 23: (eq:C4) at K = 17 is about 1.07, above its right side 0.98665909...", c4 > A('1.07') and c4 < A('1.08') and c4 > t4, c4)
print("check_b.py: all %d checks passed" % count[0])
