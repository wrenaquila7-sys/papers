"""route2_ah.py: the bound of Remark 16. The explicit mean value theorem of Akbary and Hambrook (Math. Comp. 84 (2015),
Theorem 1.2): for x >= 4 and Q > 0,
  sum_{q<=Q} q/phi(q) sum*_chi max_{y<=x} |psi(y,chi)| < c0 (4x + 2x^{1/2}Q^2 + 6x^{2/3}Q^{3/2} + 5x^{5/6}Q)(log x)^{7/2},
with c0 = 48.83236... (we use 48.84). On the dyadic blocks R <= r < 2R, R = 2^j W <= H = N^0.46, W = L^7, use
1/phi(r) <= (r/phi(r))/R and Q = 2R, and sum over the blocks. Add the cost N/L^3 of replacing T(chi) by psi(N, chi).
The result, in units of N/L^3, is printed at several L and asserted to be below 9 (it decreases in L).
Run: python3 route2_ah.py   (python-flint 0.9.0)
"""
from flint import arb, ctx
ctx.prec = 256
A = arb
c0 = A('48.84')
for Ls in ['2736.86', '1e4', '1e8', '1.6222412781006e14']:
    L = A(Ls)
    W = L**7
    e = lambda c: (c*L).exp()      # N^c / N  ->  e^{(c-1)L}, all terms relative to N
    tot = c0 * L**A('3.5') * (8/W + 16*e(A('0.96')-1) + 6*A(2)**A('1.5')/(1-A(2)**A('-0.5'))*e(A(2)/3 + A('0.23') - 1) + 10*L*e(A(5)/6 - 1))
    tot = tot + L**(-3)              # T -> psi
    val = tot*L**3
    assert val < 9, Ls
    print("L = %s : sum_{W<=r<=H} 1/phi(r) sum* |T(chi)| / (N/L^3) < %s" % (Ls, val.str(6)))
print("route2_ah.py: below 9 at every point")
