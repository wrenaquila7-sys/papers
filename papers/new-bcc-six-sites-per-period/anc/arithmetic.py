"""Selected exact checks on the gap estimates and the possible valences."""
from fractions import Fraction as Q
assert __debug__
S2=Q(1024,125)
L=Q('.71554')
assert (4*L)**2<S2
assert 27 < (8*L)**2             # D(1+sqrt(1-D^2)) <= 3sqrt(3)/4
assert Q(27,4)*Q(37,12)**2 < 9*S2
assert 4*Q(4,5)**2*(1-Q(4,5))==S2/16
# Write a > L(1+w^2). Positive quadratic for each multiple of a minus r+s*w.
for k,r,s in [(2,1,1),(3,2,1),(5,3,1),(10,7,1),(6,4,2),(5,2,0),(3,2,0)]:
    assert 4*k*L*(k*L-r)>s*s
assert 5*L>Q(32,9)
# On the trouble branch, (p-1)^2 >= 1.6(p-1)-.64
A=Q('1.6')*Q('2.862')/3-Q(8,9)
B=-Q('1.6')/3
C=(Q('1.6')*Q('.862')-Q('.64'))/3-Q(1,9)
assert A>0 and 4*A*C>B**2
print('large area quadratic minimum',float(C-B**2/(4*A)))
# Smaller area: 2a-2b0 > 4b0 and large-pair cost at the endpoint
a0=Q('.8944')
assert a0*a0<Q(4,5) and 2*a0>6*(2-2*a0)
assert (12*Q(4,5)*(1-a0))**2*Q(27,4)<S2
A=Q(16,5)
assert (4*A-A*A/(2*Q(22,7)))**2<16*S2
# Disphenoid valences, enumerate the Egyptian fractions.
triples=[]
for i in range(3,6):
    r=Q(7,12)-Q(1,i)
    for j in range(i,1+int(2/r)):
        if Q(1,j)>=r:continue
        k=1/(r-Q(1,j))
        if k.denominator==1 and k>=j:triples.append((i,j,int(k)))
assert [t for t in triples if t[0]>3]==[(4,4,12),(4,6,6)]
print('valences before the sine test', triples)
print('PASS')
