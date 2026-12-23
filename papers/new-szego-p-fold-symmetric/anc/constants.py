# constants.py -- the small numerical facts used in the proofs, checked rigorously.
#
# Exact rational arithmetic (fractions) where the fact is rational, and interval arithmetic
# (mpmath.iv, outward rounding, 60 digits) where it involves log, exp, sin, pi or arsinh.
# Run:  python3 constants.py     (assertions must be enabled, do NOT use -O)
# Each line of output names the place in the paper where the fact is used.
if not __debug__:
    raise SystemExit("run without -O: every check is an assert statement")
from fractions import Fraction as Fr
from mpmath import iv, mp
iv.dps = 60

def ok(name, cond):
    assert cond, name
    print("ok  ", name)

pi, log, exp, sin, tan, sqrt = iv.pi, iv.log, iv.exp, iv.sin, iv.tan, iv.sqrt
def asinh(x):
    return log(x + sqrt(x * x + 1))

# --- Lemma 5 (uniformity) ---
ok("Lemma 5: 4*pi < 13", 4 * pi < 13)
ok("Lemma 5: -log(1-x) <= 2x on [0,1/2] (convexity; endpoint check log 2 < 1)", log(iv.mpf(2)) < 1)

# --- Lemma 6 (nets) ---
ok("Lemma 6(b): 4(1-e)^2 sin^2(t/2)/(e^2 (2-e)^2) >= 4/(9 pi^2) >= 1/(4 pi^2) for e <= t <= pi, e <= 1/2 (sin(t/2) >= t/pi, (1-e)/(2-e) >= 1/3; 16 >= 9)", Fr(4, 9) >= Fr(1, 4))
ok("Lemma 6(b): d_0 = 2 arsinh(1/(2 pi)) > 0", 2 * asinh(1 / (2 * pi)) > 0)

# --- Lemma 7 (Hayman's theorem) ---
ok("Lemma 7: 2 arsinh(tan(1/4)) < 0.506", 2 * asinh(tan(iv.mpf(1) / 4)) < iv.mpf("0.506"))
ok("Lemma 7: 2*0.506 = 1.012", 2 * Fr(506, 1000) == Fr(1012, 1000))

# --- Corollary 9 (local form) ---
ok("Corollary 9: depth window, (1/9)/2 = 1/18 and 4*18 = 72, weight 2*18 = 36",
   Fr(1, 9) / 2 == Fr(1, 18) and 4 * 18 == 72 and 2 * 18 == 36)
# 2(1-l) sin(7l/4) > 3.1 l for 0 < l <= 1/10: by sin x >= x - x^3/6 the left side divided by l is at least
# 3.5 (1-l)(1 - (7l/4)^2/6), which decreases in l on (0, 1/10]; check the endpoint exactly.
l = Fr(1, 10)
ok("Proof of Theorem 1: 2(1-l) sin(7l/4) > 3.1 l for 0 < l <= 1/10",
   Fr(7, 2) * (1 - l) * (1 - (Fr(7, 4) * l) ** 2 / 6) > Fr(31, 10))

# --- Proof of Theorem 1 (Section 5) ---
L = 4 - log(iv.mpf(2))
ok("Proof of Theorem 1: L = 4 - log 2 > 3.3 and L - 1.012 > 2.29", (L > iv.mpf("3.3")) and (L - iv.mpf("1.012") > iv.mpf("2.29")))

# --- Corollary 3 (Szego) ---
for p in (5, 6, 7):
    ok("p = %d: 2/p > 1/4 (only B <= 1/4 is needed)" % p, Fr(2, p) > Fr(1, 4))
ok("p = 8: 2/p = 1/4 (the strict bound B < 1/4 is needed)", Fr(2, 8) == Fr(1, 4))
ok("exponents 2/p - 1 for p = 5,6,7,8 are -3/5, -2/3, -5/7, -3/4",
   [Fr(2, p) - 1 for p in (5, 6, 7, 8)] == [Fr(-3, 5), Fr(-2, 3), Fr(-5, 7), Fr(-3, 4)])

# --- Corollary 4 (Hardy spaces) and Section 1.4 ---
ok("1/0.23 < 4.35", 1 / Fr(23, 100) < Fr(435, 100))
ok("1/0.46 > 2.17 and 2 + 2/157 < 2.013", (1 / Fr(46, 100) > Fr(217, 100)) and (2 + Fr(2, 157) < Fr(2013, 1000)))
ok("1/2 - 1/320 = 0.496875", Fr(1, 2) - Fr(1, 320) == Fr(496875, 1000000))

# --- Section 7 (the cases p >= 9) ---
q = Fr(4 * (73 + 1), (73 + 2) ** 2)
c = 1 - 2 * q
ok("Section 7: q = 296/5625, c = 1-2q = 5033/5625", q == Fr(296, 5625) and c == Fr(5033, 5625))
J = lambda w: (w + 1 / w) / 2
ok("Section 7: J(74) = 2/q - 1 (the slit [1,74] has length 73)", J(Fr(74)) == 2 / q - 1)
ok("Section 7: 77 < (7/5)^13 < 80", 77 < Fr(7, 5) ** 13 < 80)
u = Fr(501, 500) * Fr(7, 5)
ok("Section 7: H <= (u+1/u)/2 < 1.06 at u = (501/500)(7/5)", J(u) < Fr(106, 100))
ok("Section 7: 2((1+1.06)/q - 1) < 77", 2 * ((1 + Fr(106, 100)) / q - 1) < 77)
ok("Section 7: (226/125)^2500 > 13^577, i.e. log(226/125)/log 13 > 577/2500 = 0.2308", 226 ** 2500 > 125 ** 2500 * 13 ** 577)
ok("Section 7: 0.2308 > 2/9", Fr(2308, 10000) > Fr(2, 9))
lam = log(iv.mpf(226) / 125) / log(iv.mpf(13))
ok("Section 7: log(226/125)/log 13 lies in (0.23089, 0.23090)", (lam > iv.mpf("0.23089")) and (lam < iv.mpf("0.23090")))
ok("Section 7: 13^(2/9) < 1.7683 < 1.808 = 226/125", Fr(17683, 10000) ** 9 > 13 ** 2 and Fr(17683, 10000) < Fr(226, 125) == Fr(1808, 1000))
ok("Section 7: 1 - exp(-x) >= x/2 for 0 <= x <= log 2 (concavity; endpoint check 1/2 >= (log 2)/2)", log(iv.mpf(2)) / 2 < iv.mpf(1) / 2)
ok("Section 7: 6*100/10000 + 2*pi/100 < 1/2", iv.mpf(600) / 10000 + 2 * pi / 100 < iv.mpf(1) / 2)
ok("Section 7: (2n-1)/(16n) < 1/8 and 1 - 10000/n - 1/8 > 0 for n > 20000", Fr(2, 16) == Fr(1, 8) and 1 - Fr(10000, 20000) - Fr(1, 8) > 0)
print("all checks passed")
