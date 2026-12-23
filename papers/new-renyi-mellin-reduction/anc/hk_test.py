# High-order necessary tests of the note's Conjecture 7 (condition (d): s_k = k! Lbar_{k+4}/(2(k+4)(k+5)) is a Stieltjes moment
# sequence) on the Astra builder's high-contrast witness (astra_v6build/QUBIT_ALL.md sec. 5.1: a qubit against a 3-dimensional
# partner with spectra 3000, 2996, 2900 and 36, 2996, 2880), where the builder's radial source h loses its Taylor signs from
# degree 2647 on. A Stieltjes sequence has every Hankel minor det[s_{k+i+j}]_{i,j<m} >= 0 for every shift k (t^k dmu is a
# positive measure). EXACT arithmetic (python-flint fmpz_poly / fmpq). Scaling a pair by a constant multiplies s_k by c^(k+4) and
# does not change the signs. Lbar_p of the non-strict pair below equals that of the strict pair (A, D/z), (B, zE), z = 999/1000.
# Usage: python hk_test.py [list of window starts k0]      (each window uses the orders p = k0+4 .. k0+10)
import sys, time
from math import comb
from flint import fmpz, fmpq, fmpz_poly, fmpz_mat
t0 = time.time()
K0 = [int(x) for x in sys.argv[1:]] or [0, 20, 100, 300, 700, 1200, 1800, 2400, 2640, 2700, 3000, 3400, 3990]
targets = sorted({k0 + 4 + j for k0 in K0 for j in range(7)})
pmax = max(targets)
# ---- the witness, integers
a, b = 10001, 10000; d = a*b
l = [1, 2, 2]; kv = [2, -4, 3]
X0 = [[3000 if i == j and i == 0 else 2996 if i == j and i == 1 else 2900 if i == j else 0 for j in range(3)] for i in range(3)]
Y0 = [[(2880 if i == j else 0) - 316*l[i]*l[j] + 4*kv[i]*kv[j] for j in range(3)] for i in range(3)]
A = [[X0[i][j] + Y0[i][j] for j in range(3)] for i in range(3)]      # = 2 A_*
D = [[X0[i][j] - Y0[i][j] for j in range(3)] for i in range(3)]      # = 2 D_*
B = [[a*a, 0], [0, b*b]]; E = [[0, d], [d, 0]]                      # = ab (q + t sigma_z), ab sigma_x  (B +- E rank one)
# ---- characteristic polynomial of A + zeta D as polynomials in zeta: E1 (deg 1), E2 (deg 2), E3 (deg 3)
def padd(p, q): return fmpz_poly([ (p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))])
ent = [[fmpz_poly([A[i][j], D[i][j]]) for j in range(3)] for i in range(3)]
E1 = ent[0][0] + ent[1][1] + ent[2][2]
E2 = (ent[0][0]*ent[1][1] - ent[0][1]*ent[1][0]) + (ent[0][0]*ent[2][2] - ent[0][2]*ent[2][0]) + (ent[1][1]*ent[2][2] - ent[1][2]*ent[2][1])
E3 = (ent[0][0]*(ent[1][1]*ent[2][2] - ent[1][2]*ent[2][1]) - ent[0][1]*(ent[1][0]*ent[2][2] - ent[1][2]*ent[2][0])
      + ent[0][2]*(ent[1][0]*ent[2][1] - ent[1][1]*ent[2][0]))
e1q = fmpz_poly([a*a + b*b]); e2q = fmpz_poly([a*a*b*b, 0, -d*d])
# ---- tensor matrix M = A (x) B + D (x) E  (6x6 integers)
M = fmpz_mat(6, 6, [A[i][j]*B[k][m] + D[i][j]*E[k][m] for i in range(3) for k in range(2) for j in range(3) for m in range(2)])
def tr(Mt): return sum(Mt[i, i] for i in range(6))
# ---- recurrences
P = [fmpz_poly([3]), E1, E1*E1 - 2*E2]                       # P_k(zeta) = Tr (A + zeta D)^k
Q = [fmpz_poly([2]), e1q]                                    # Q_k(zeta) = Tr (B + zeta E)^k
Lbar = {}
Pm3, Pm2, Pm1 = None, P[0], P[1]; Qm2, Qm1 = Q[0], Q[1]; Mp = M      # P_{k-3}, P_{k-2}, P_{k-1} and Q_{k-2}, Q_{k-1} at k = 2
for k in range(2, pmax + 1):
    if k == 2: Pk = P[2]                                    # Newton: p_2 = e_1 p_1 - 2 e_2
    else: Pk = E1*Pm1 - E2*Pm2 + E3*Pm3                     # p_k = e_1 p_{k-1} - e_2 p_{k-2} + e_3 p_{k-3}, p_0 = 3
    Qk = e1q*Qm1 - e2q*Qm2
    Mp = Mp*M                                               # M^k
    if k in targets:
        # exact self-checks of the recurrences at zeta = +-1 (A + D = 2 X0, A - D = 2 Y0; B + E has eigenvalues a^2+b^2, 0)
        assert Pk(fmpz(1)) == 2**k*(3000**k + 2996**k + 2900**k), 'P(1)'
        assert Pk(fmpz(-1)) == 2**k*(36**k + 2996**k + 2880**k), 'P(-1)'
        assert Qk(fmpz(1)) == (a*a + b*b)**k and Qk(fmpz(-1)) == (a*a + b*b)**k, 'Q(+-1)'
        assert Pk.degree() <= k and Qk.degree() <= k
        ref = fmpq(0)
        for n in range(0, k + 1, 2):
            ref += fmpq(Pk[n]*Qk[n], comb(k, n))
        Lbar[k] = 2*(fmpq(tr(Mp)) - ref)
        print('p=%d done, t=%.0fs' % (k, time.time() - t0), flush=True)
    Pm3, Pm2, Pm1 = Pm2, Pm1, Pk
    Qm2, Qm1 = Qm1, Qk
# ---- closed form at four
def comm2(X, Y, n):
    C = [[sum(X[i][r]*Y[r][j] - Y[i][r]*X[r][j] for r in range(n)) for j in range(n)] for i in range(n)]
    return sum(C[i][j]*C[i][j] for i in range(n) for j in range(n))
if 4 in Lbar:
    cf = fmpq(2*comm2(A, D, 3)*comm2(B, E, 2), 3)
    print('Lbar_4 == (2/3)||[A,D]||^2||[B,E]||^2 :', Lbar[4] == cf, flush=True)
    assert Lbar[4] == cf
def fact(n):
    r = fmpz(1)
    for i in range(2, n + 1): r *= i
    return r
def det(Mx):
    n = len(Mx)
    if n == 1: return Mx[0][0]
    if n == 2: return Mx[0][0]*Mx[1][1] - Mx[0][1]*Mx[1][0]
    return sum((-1)**j*Mx[0][j]*det([row[:j] + row[j+1:] for row in Mx[1:]]) for j in range(n))
def ratio(x, y):   # float of x/y for fmpq
    q = x/y; num, den = int(q.p), int(q.q)
    sgn = -1 if num < 0 else 1; num = abs(num)
    sh = max(num.bit_length(), den.bit_length()) - 900
    if sh > 0: num >>= sh; den >>= sh
    return sgn*(num/den if den else float('inf'))
allok = True
for factorial in (True, False):
    print('==== %s' % ('s_k = k! Lbar_{k+4}/(2(k+4)(k+5))  [the note\'s sequence]' if factorial else 'CONTROL: the same without k!  (must fail)'), flush=True)
    for k0 in K0:
        s = {}
        f = fact(k0)
        for j in range(7):
            k = k0 + j
            if j > 0: f = f*k
            s[k] = (fmpq(f) if factorial else fmpq(1))*Lbar[k + 4]/(2*(k + 4)*(k + 5))
        pos = all(s[k0 + j] > 0 for j in range(7))
        if factorial and not pos: allok = False
        out = ['all s_k > 0: %s' % pos]
        for m in (2, 3, 4):
            worst = None
            for sh in range(0, 7 - (2*m - 2)):
                H = [[s[k0 + sh + i + j] for j in range(m)] for i in range(m)]
                dt = det(H); dg = fmpq(1)
                for i in range(m): dg *= H[i][i]
                r = ratio(dt, dg) if dg != 0 else float('nan')
                worst = r if worst is None else min(worst, r)
            out.append('m=%d min det/diag %.3e' % (m, worst))
            if factorial and worst < 0: allok = False
        print('k0=%4d (orders %d..%d): ' % (k0, k0 + 4, k0 + 10) + ' | '.join(out), flush=True)
print('NOTE SEQUENCE: ALL MINORS >= 0' if allok else 'NOTE SEQUENCE: NEGATIVE MINOR FOUND', '| total %.0fs' % (time.time() - t0))
