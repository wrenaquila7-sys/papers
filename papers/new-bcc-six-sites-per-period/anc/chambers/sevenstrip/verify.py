"""Check the two rational upper bounds. No floating point, no optimization."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from itertools import combinations_with_replacement
import json
from reinforced import constraints

def upper(B,a,b,A):
    if a==b==0 and B>0:return A*B
    assert min(B,a,b)>0
    K=10**12
    v=F(isqrt(int(a*b*A*K*K)),K)
    assert v*v<=a*b*A
    return A*(B-2*v) if B*B>9*a*b*A else B**3/(27*a*b)

def check(d,t,x,y,A,fn=constraints,nextra=0):
    w=[F(a,10**8) for a in x]
    L=[F(a,10**8) for a in y]
    assert len(w)==40+d+nextra and min(L)>=0
    def cost(w):
        r=fn(w,t,d)
        assert len(r)==len(L)
        return sum(i*j for i,j in zip(r,L))
    C=-cost(w)
    S=[]
    for i in range(len(w)):
        a,b=w.copy(),w.copy()
        a[i]+=1
        b[i]-=1
        g=(cost(a)-cost(b))/2
        C+=w[i]*g
        if i>=3:C+=5*abs(g)
        S.append(g)
    assert S[2]>0
    return upper(C/S[2],S[0]/S[2],S[1]/S[2],A)/(7 if d==6 else d)

def run(d,A,debug=False):
    todo=set(combinations_with_replacement(range(1,10),2))
    vals=[]
    for t,x,y in json.loads(Path(__file__).with_name('t'+str(d)+'.json').read_text()):
        todo.remove(tuple(t))
        v=check(d,t,x,y,A)
        vals.append(v)
        if debug or v*v>=F(1024,125):print(d,*t,'upper x 10^8',int(v*10**8)+1)
    assert not todo
    v=max(vals)
    print(d,len(vals),'maximum upper x 10^8',int(v*10**8)+1,'strict',v**2<F(1024,125),flush=True)
    assert v*v<F(1024,125)
if __name__=='__main__':
    A=F(43,10)
    assert A*A>F(9,4)*F(1024,125)
    for d in (5,7):run(d,A)

