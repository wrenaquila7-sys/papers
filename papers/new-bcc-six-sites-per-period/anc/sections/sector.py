from fractions import Fraction as F
top = 0
for i in range(1000):
    r = F(i, 1000)
    u = 1 + F(i + 1, 1000)
    sq = 4 * (1 - r*r) * (F(22,7) * (2*u + F(17,20)*u*u) / (1 + r + F(17,10)))**2
    top = max(top,sq)
assert top < F(17,2)**2 < F(9*1024,125)
print("PASS sector", top)

top = 0
for i in range(1000):
    r = F(i,1000)
    v, u = 1 + r, 1 + r + F(1,1000)
    if i < 780:
        bound = (4*u - v**3/6 - v**5/160 + F(11,7)*u*u) / 2
    else:
        bound = F(44,7)
    top = max(top, 4*(1-r*r)*(bound+u*u/2)**2)
assert top < F(99,10)**2 < F(49*256,125)
print("PASS ear",top)

