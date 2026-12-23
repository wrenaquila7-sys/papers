# certificate.py -- exact integer certificate for Lemma 13 (a) and (c) of Section 7:
#
#     (P nu)(r) := (1/pi) * int_0^pi W * nu(Y) d(theta)  >=  (226/125) * nu(r)   for 1 <= r <= R = (7/5)^13,
#
# where, at w = r^(1/13) e^(i theta), Y = |phi(w)| and W = |w phi'(w)/phi(w)| for the slit map phi
# (slit of length 73, dilation s = 501/500) and nu is the rational test function of
# D. Beliaev, Nonlinearity 21 (2008) 1435-1442, Section 3. Notation as in the paper:
#     q = 296/5625, c = 1-2q = 5033/5625, u = s r^(1/13), H = (u+1/u)/2, x = cos(theta),
#     V = sqrt((x+cH)^2 + (1-c^2)(H^2-1)), Z = (H+x+V)/(2q), Y = Z + sqrt(Z^2-1), W = sqrt((H-x)/V).
# The program also checks: nu is strictly decreasing and positive on [0,80]; 77 < R < 80;
# Y < 77 on the range used; (226/125)^2500 > 13^577.
#
# Integer arithmetic only (Python 3 standard library: math.isqrt, math.comb).
# Run with assertions enabled:   python3 certificate.py      (do NOT use -O)
# Expected output: 1808399   (the certified lower bound for min (P nu)/nu, in millionths, rounded down).
# Every assert must pass; a failed assert or an IndexError means the certificate is NOT established.
#
# How the enclosures work (see also README.txt):
#   A, d, e   numerator coefficients and denominator d + e*x of nu, all multiplied by 10^12.
#   B         numerator of nu'. Its negativity on [0,40) and [40,80] is shown by the substitution
#             x = a + 40 t/(1+t): all coefficients of (1+t)^5 B are negative.
#   nu[i]     floor(T * nu(i/Q)), on the grid i/Q, Q = 4096, 0 <= i <= 80 Q.
#   grid(N)   outward-rounded enclosures of cos at the N+1 angles k*pi/N (repeated half-angle
#             formula and reflection), in units of 1/S; returned per cell in units of 1/(D S).
#   H(j)      floor(S * H) at r^(1/13) = j/P, P = 1280 (512 bins of width 1/1280 on [1, 7/5]).
#   lower()   for one bin and all 2048 angular cells: an upper bound y for S*Y (by monotonicity of Y
#             in H and x), an upper bound v for D*S*V on the cell (convexity of V^2 in x, monotonicity
#             in H), a lower bound w for T*W; nu is taken rounded down at a grid point above Y
#             (nu decreases) and rounded up at a grid point below r in the denominator.
#
if not __debug__:
    raise SystemExit("run without -O: the certificate consists of its assert statements")
from math import isqrt, comb
A = [7147900000000,8928000000000,-77650000000,1733000000,-20598000,95353]
d,e = 2715400000000,13284500000000
B = [(j+1)*d*(A+[0])[j+1]+(j-1)*e*A[j] for j in range(6)]
for a in [0,40]:
    # (1+t)^5 times the derivative numerator at x = a+40*t/(1+t)
    b = [40**j*sum(comb(i,j)*a**(i-j)*B[i] for i in range(j,6)) for j in range(6)]
    assert all(sum(comb(5-j,i-j)*b[j] for j in range(i+1))<0 for i in range(6))
Q,S,T = 4096,2**42,2**24
def test(i):
    n = A[-1]
    for j in range(1,6):
        n = n*i+A[5-j]*Q**j
    return n*T//((d*Q+e*i)*Q**4)
nu = [test(i) for i in range(80*Q+1)]
assert nu[-1]>0
assert 226**2500>125**2500*13**577
C,D = 5033,5625
def grid(N):
    x = [(S,S),(-S,-S)]
    while len(x)-1<N:
        y = [(isqrt((S+l)*S//2),min(S,isqrt((S+h)*S//2)+1)) for l,h in x]
        y[-1] = (0,0)
        x = y+[(-h,-l) for l,h in y[-2::-1]]
    assert len(x)==N+1
    return [(D*x[i+1][0],D*x[i][1]) for i in range(N)]
def H(j):
    a,b = 501*j,500*P
    return (a*a+b*b)*S//(2*a*b)
def lower(i,j,boxes):
    a,b = H(i),H(j)+1
    c = C*b
    g = (D*D-C*C)*(b*b-S*S)
    total = 0
    for l,h in boxes:
        vl = (l+c)**2
        vh = (h+c)**2
        v = isqrt(vh+g)+1
        z = (D*b+h+v)//592+1
        y = z+isqrt(z*z-S*S)+1
        if vl>vh:
            v = isqrt(vl+g)+1
        w = isqrt((D*a-h)*T*T//v)
        total += w*nu[(y*Q+S-1)//S]
    return total, len(boxes)*T*(nu[Q*i**13//P**13]+1)
P = 1280
assert H(7*P//5)+1 < 106*S//100
assert 77*5**13 < 7**13 < 80*5**13
assert 2*(206*D-29600) < 77*29600
boxes = grid(2048)
least = 10**9
for i in range(P,7*P//5):
    x,y = lower(i,i+1,boxes)
    least = min(least,10**6*x//y)
assert least>=1808000
print(least)
