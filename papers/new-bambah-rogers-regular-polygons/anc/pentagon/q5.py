# Exact arithmetic in Q(sqrt5): (a + b sqrt5)/d, a,b,d python ints, d>0.
from math import gcd
class Q5:
    __slots__=('a','b','d')
    def __init__(s,a=0,b=0,d=1):
        if d<0: a,b,d=-a,-b,-d
        g=gcd(gcd(a,b),d)
        if g>1: a//=g; b//=g; d//=g
        s.a,s.b,s.d=a,b,d
    def __add__(s,o):
        o=q(o)
        if s.d==o.d: return Q5(s.a+o.a,s.b+o.b,s.d)
        return Q5(s.a*o.d+o.a*s.d,s.b*o.d+o.b*s.d,s.d*o.d)
    __radd__=__add__
    def __neg__(s): return Q5(-s.a,-s.b,s.d)
    def __sub__(s,o): return s+(-q(o))
    def __rsub__(s,o): return q(o)-s
    def __mul__(s,o):
        o=q(o); return Q5(s.a*o.a+5*s.b*o.b,s.a*o.b+s.b*o.a,s.d*o.d)
    __rmul__=__mul__
    def inv(s):
        n=s.a*s.a-5*s.b*s.b
        if n==0: raise ZeroDivisionError
        return Q5(s.a*s.d,-s.b*s.d,n)
    def __truediv__(s,o): return s*q(o).inv()
    def __rtruediv__(s,o): return q(o)*s.inv()
    def sign(s): return sgn(s.a,s.b)
    def __lt__(s,o): return (s-o).sign()<0
    def __le__(s,o): return (s-o).sign()<=0
    def __gt__(s,o): return (s-o).sign()>0
    def __ge__(s,o): return (s-o).sign()>=0
    def __eq__(s,o):
        o=q(o); return s.a*o.d==o.a*s.d and s.b*o.d==o.b*s.d
    def __hash__(s): return hash((s.a,s.b,s.d))
    def __float__(s): return (s.a+s.b*5**0.5)/s.d
    def __repr__(s): return '(%d%+d*s5)/%d'%(s.a,s.b,s.d)
def q(x): return x if isinstance(x,Q5) else Q5(int(x)) if isinstance(x,int) else Q5(x.numerator,0,x.denominator)
def sgn(a,b):
    # sign of a+b sqrt5, exactly
    if b==0: return (a>0)-(a<0)
    if a==0: return (b>0)-(b<0)
    if a>0 and b>0: return 1
    if a<0 and b<0: return -1
    t=a*a-5*b*b            # never 0 for (a,b)!=(0,0)
    if a>0: return 1 if t>0 else -1     # a>0>b : a>|b|sqrt5 iff a^2>5b^2
    return -1 if t>0 else 1
S5=Q5(0,1)
G=Q5(1,1,2)
if __name__=='__main__':
    import random
    random.seed(1)
    assert G*G==G+1 and S5*S5==5
    for _ in range(200000):
        a,b=random.randint(-50,50),random.randint(-50,50)
        v=a+b*5**0.5
        assert sgn(a,b)==((v>1e-9)-(v<-1e-9))
    x=Q5(3,-7,4); assert x*x.inv()==1 and (x/G)*G==x
    # big near-cancellation: Fibonacci/Lucas units
    L0,L1,F0,F1=2,1,0,1
    for k in range(200):
        # g^k = (L_k+F_k s5)/2 ; conj = (L_k-F_k s5)/2 = (-1/g)^k
        assert sgn(L0,-F0)==(1 if k%2==0 else -1)
        L0,L1=L1,L0+L1; F0,F1=F1,F0+F1
    print('q5 self-tests pass')
