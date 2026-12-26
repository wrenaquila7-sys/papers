"""Second implementation of the numbers that version 2 adds to the paper.

Ball arithmetic (Arb, via python-flint), 256 bits, one thread. Every printed
inequality is asserted. Run from any directory:  python3 check_v2_numbers.py

Sections:
  1. Lemma 28 (the shift bound in Appendix C): the two numerical constants.
  2. The products 27*eps against the allowances kept in the paper.
  3. Section 7.2: the two rows of the table, with their side conditions.
  4. Remark 29: the term of T_6 at N = 2^642 and the product on [u, 19).
  5. The endpoints of the covers against e^32.7 and e^32.72.
  6. Theorem 2 (the 7/8 hypothesis): on each of the 950 stored intervals and the
     added interval, the main factor f(s_1/(1+eps_J)) of Lemma 27 is at least
     f(s_1) - Delta*e^(2-s_1), with eps_J = 0.00477 and Delta = 0.73458
     (a direct check of a consequence of Lemma 28).
"""
import json
from pathlib import Path
from flint import arb, ctx, fmpq

ctx.prec = 256
ctx.threads = 1

HERE = Path(__file__).resolve().parent
ANC = HERE.parent
gamma = arb.const_euler()
c0 = 2 * gamma.exp()                      # 2 e^gamma
U_low = 2 * (-gamma).exp() * arb('0.6601618158')


def ok(cond, msg):
    assert cond, msg
    print('OK  ', msg)


def f(t):
    """Lower sieve function for 0 < t <= 4: 0 on (0,2], 2e^g log(t-1)/t on [2,4]."""
    if t <= 2:
        return arb(0)
    assert t <= 4
    return c0 * (t - 1).log() / t


def e2h(s):
    """e^2 h(s), h as in BJS (7)."""
    if s <= 2:
        return arb(1)
    if s <= 3:
        return (2 - s).exp()
    return 3 * (2 - s).exp() / s


print('1. Lemma 28')
K = arb(75) / 74
ok(2 < K.exp() < 3, '2 < e^K < 3 for K = 75/74')
small = c0 * K * arb(1).exp()
large = K * c0 / 3 * (5 * K - 2).exp()
ok(small < 10, f'c0*K*e = {small.str(12)} < 10')
ok(large < 27, f'(K*c0/3) e^(5K-2) = {large.str(12)} < 27')
# e^{Kj}/j! is largest at j = 2 when 2 < e^K < 3
terms = [(K * j).exp() / arb(j + 1).gamma() for j in range(0, 12)]
ok(all(terms[2] > t for i, t in enumerate(terms) if i != 2), 'e^{Kj}/j! is largest at j = 2 (checked for j <= 11; ratio e^K/(j+1) < 1 beyond)')

print('2. 27*eps against the allowances')
for name, eps, allowance, label in [
        ('(I4\') JS, eps = 0.0005543', arb('0.0005543'), 113 * arb('0.0005543'), '113*eps (C1 = 113, C2 = 114 in Appendix B)'),
        ('Lemma T, eps_J = 0.00477', arb('0.00477'), arb('0.73458'), 'Delta = 0.73458'),
        ('(I5) Chen Prop. 2, eps = 1.452e-7', arb('1.452e-7'), arb('132.6') * arb('1.452e-7'), '132.6*eps'),
        ('Section 7.2, eps = 0.00477', arb('0.00477'), None, '')]:
    v = 27 * eps
    if allowance is None:
        print('    ', name, '27*eps =', v.str(10))
    else:
        ok(v < allowance, f'{name}: 27*eps = {v.str(10)} < {label} = {allowance.str(10)}')
ok(abs(arb('0.00477') * 154 - arb('0.73458')) < arb('1e-60'),
   'Delta = 0.73458 equals 0.00477*154 (the allowance of version 1)')

print('3. Section 7.2 table')
eps = arb('0.00477')
for (L, M, alpha, b, xi, claim, cfloor) in [
        (73, 11, fmpq(274, 1000), arb('2.001'), 142, '5.119', '0.146'),
        (200, 10, fmpq(2, 10), arb(2), None, '7.637', None)]:
    Lb = arb(L)
    a = arb(alpha)
    sq = M * (fmpq(1, 2) - alpha)
    s = arb(sq)
    z = (Lb / M).exp()
    logH = Lb / 2 - (b + 1) * Lb.log()
    slack = a * Lb - (b + 1) * Lb.log() - arb(1155).log()
    ok(2 < s <= 3, f'L>={L}: s = M(1/2-alpha) = {s.str(6)} in (2,3]')
    ok(s >= 2, f'L>={L}: D = N^(1/2-alpha) >= z^2')
    ok(z >= 694, f'L>={L}: z = e^(L/M) = {z.str(8)} >= 694')
    ok(logH > arb(25).log(), f'L>={L}: H = sqrt(N)/L^(b+1) >= 25 (log H = {logH.str(8)})')
    ok(slack > 0, f'L>={L}: level slack alpha*L-(b+1)log L-log 1155 = {slack.str(8)} > 0 (so 1155 D <= H)')
    ok(a - (b + 1) / Lb > 0, f'L>={L}: the slack increases (alpha > (b+1)/L)')
    if xi is not None:
        V = 1 - arb(xi) / Lb ** 2
    else:
        V = (1 - arb('1.002') * M / (z - 1)) * (1 - arb(M) ** 2 / (2 * Lb ** 2))
    ok(V > 0, f'L>={L}: V_* = {V.str(10)} > 0')
    brace = f(s) - 27 * eps * (2 - s).exp()
    ok(brace > 0, f'L>={L}: brace f(s) - 27*eps*e^(2-s) = {brace.str(10)} > 0')
    rem = arb('0.081') / (U_low * Lb ** (b - 2))
    coeff = M * V * brace - rem
    ok(coeff > arb(claim), f'L>={L}: coefficient = {coeff.str(12)} > {claim}')
    shifted = M * V * f(s / (1 + eps)) - rem
    print('     (with f(s/(1+eps)) itself the coefficient is', shifted.str(10) + ')')
    if cfloor is not None:
        ok(arb(claim) > arb(cfloor), f'{claim} > {cfloor}, so (I7) holds')
    else:
        ok(arb(claim) * U_low * Lb.exp() / Lb ** 2 > 1, f'L={L}: {claim}*U_low*N/L^2 > 1, so S(A,z) >= 2')

print('4. Remark 29')
rows = json.loads((ANC / 'expected/second/cert_qrhB3_K14_350_51046.json').read_text())['rows']
L = 642 * arb(2).log()
hit = [r for r in rows if arb(r[0]) < L < arb(r[1])]
ok(len(hit) == 1 and hit[0][2] == 48 and hit[0][3] == 0.1,
   f'log N = 642 log 2 = {L.str(10)} lies in the stored interval [{hit[0][0]}, {hit[0][1]}] with (M, lambda) = (48, 0.1)')
for lam_name, lam in [('binary64 0.1', arb(hit[0][3])), ('exactly 1/10', arb(1) / 10)]:
    logz = L / 48
    logD = lam.log() + L / 8 - 3 * L.log() - arb(1155).log()     # D_s = lambda N^(1/8) / (1155 L^3)
    s = logD / logz
    ok(logz > arb(10372).log(), f'[{lam_name}] z = N^(1/48) = {logz.exp().str(10)} > 10372')
    ok(2 < s <= 4, f'[{lam_name}] s = log D_s/log z = {s.str(10)}')
    chain = [239, 103, 29, 23, 19, 17]
    lp = [arb(p).log() for p in chain]
    ok(lp[0] < logz, f'[{lam_name}] 239 < z')
    # nonzero term of T_6(D, z): p1 > ... > p6, tests at m = 2, 4 (same parity as 6), final failure at m = 6
    for m in (2, 4):
        t = sum(lp[:m - 1]) + 3 * lp[m - 1]
        ok(t < logD, f'[{lam_name}] ' + ' '.join(f'p{i}' for i in range(1, m)) + f' p{m}^3 < D (margin {(logD - t).str(8)})')
    t = sum(lp[:5]) + 3 * lp[5]
    ok(t >= logD, f'[{lam_name}] p1...p5 p6^3 >= D (margin {(t - logD).str(8)})')
    logY = logD - sum(lp[:5])
    u = (logY / 3).exp()
    ok(16 < u < 17, f'[{lam_name}] u = Y^(1/3) = {u.str(12)} with Y = D_s/(239*103*29*23*19), so [u,19) contains only the prime 17')
    sp = logY / lp[4]
    ok(1 <= sp < 3, f'[{lam_name}] s\' = log Y/log 19 = {sp.str(12)} in [1,3), so T_1(Y,19) = V(u) - V(19) is not zero')
    bound = K * lp[4] / u.log()
    ok(bound < arb('1.0636'), f'[{lam_name}] (75/74) log 19/log u = {bound.str(12)} < 1.0636')
    ok(arb(16) / 15 > arb('1.0636'), 'the product (1 - 1/16)^(-1) = 16/15 = 1.0666... > 1.0636')

print('5. Endpoints')
ok(arb('32.7').exp() < 159011874857757, f'e^32.7 = {arb("32.7").exp().str(25)} < 159011874857757')
ok(arb('32.72').exp() < 162224127810051, f'e^32.72 = {arb("32.72").exp().str(25)} < 162224127810051')

print('6. Theorem 2 rows with the main factor of Lemma 27')
Kj = 1 + arb('0.00477')
Delta = arb('0.73458')
files = [ANC / 'expected/second/cert_qrhB3_K14_350_51046.json',
         ANC / 'expected/second/cert_qrhB3p_K14_51046_159011874857757.json']
allrows = []
for p in files:
    allrows += json.loads(p.read_text())['rows']
allrows.append([159011874857757.0, 162224127810051.0, 20, 0.1])
ok(len(allrows) == 951, 'rows: 501 + 449 stored, plus the added interval')
ok(all(a[1] == b[0] for a, b in zip(allrows, allrows[1:])), 'adjacent rows share endpoints')
mingap = None
for r in allrows:
    L1, M, lam = arb(r[0]), r[2], arb(r[3])
    s1 = (lam.log() + L1 / 8 - 3 * L1.log() - arb(1155).log()) / (L1 / M)
    assert 2 < s1 <= 4
    gap = f(s1 / Kj) - (f(s1) - Delta * (2 - s1).exp())
    assert gap > 0
    if mingap is None or gap < mingap[0]:
        mingap = (gap, r)
ok(mingap[0] > 0, f'all 951 rows: f(s1/(1+eps_J)) - (f(s1) - Delta e^(2-s1)) > 0; least {mingap[0].str(8)} at {mingap[1][:4]}')
print('ALL CHECKS PASSED')
