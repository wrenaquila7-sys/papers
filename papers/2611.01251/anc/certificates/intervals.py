"""Outward integer interval operations on a regular mesh."""
from ctypes import CDLL, c_int, c_int64
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import numpy as np

HERE=Path(__file__).resolve().parent
SCALE=10**8
LIB=CDLL(str(HERE/'convolution.so'))
ARR=np.ctypeslib.ndpointer(dtype=np.int64,ndim=1,flags='C_CONTIGUOUS')
LIB.cell_product.argtypes=[ARR,ARR,c_int,c_int64,c_int,ARR]
LIB.cell_product.restype=c_int

def conv(a,b,ceil):
    n=len(a)
    assert len(b) == n and 0 < n <= 2**21
    out=np.zeros(n+1,dtype=np.int64)
    code=LIB.cell_product(np.ascontiguousarray(a),np.ascontiguousarray(b),n,SCALE,ceil,out)
    if code:raise ArithmeticError(f'digit, allocation or range failure {code}')
    return out

def test_product():
    for prime in (998244353,1004535809,469762049):
        assert all(prime%d for d in range(2,isqrt(prime)+1))
        size=2**21
        root=pow(3,(prime-1)//size,prime)
        assert (prime-1)%size==0 and pow(root,size//2,prime)==prime-1
    rng=np.random.default_rng(762)
    for n in (8,23,71,257):
        a=rng.integers(0,8*SCALE,n,dtype=np.int64)
        b=rng.integers(0,8*SCALE,n,dtype=np.int64)
        a[:n//5]=0;b[-n//5:]=0
        for up in (0,1):
            v=conv(a,b,up)
            for i in range(1,n+1):
                z=sum(int(a[j])*int(b[i-1-j]) for j in range(i))
                assert v[i]==(z+up*(n*SCALE-1))//(n*SCALE)
    print('direct integer convolution oracle passed',flush=True)

def cell(h):
    lo,hi=h
    return np.minimum(lo[:-1],lo[1:]),np.maximum(hi[:-1],hi[1:])

def posconv(a,b):
    return conv(a[0],b[0],0),conv(a[1],b[1],1)

def fraciv(v):
    return F(int(v[0]),SCALE),F(int(v[1]),SCALE)

def plus(x,y,k=1):
    return (x[0]+k*y[0],x[1]+k*y[1]) if k>=0 else (x[0]+k*y[1],x[1]+k*y[0])

def imul(x,y):
    p=[a*b for a in x for b in y]
    return min(p),max(p)

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def leq(a,b):
    return all(x<=y for x,y in zip(a,b))

def parts(r):
    return product(*(range(a+1) for a in r))

def total(r,cuts):
    return sum(a*b for a,b in zip(r,cuts))

def ratarray(vlo,vhi,x,y):
    # integer rectangle times an exact rational interval. All four products
    # use Python arbitrary-precision arithmetic if signed int64 is too small.
    def mul(a,b):
        num,den=b.numerator,b.denominator
        maxa=max(abs(int(a.min())),abs(int(a.max())))
        if maxa*abs(num)>=2**61 or den>=2**61:
            arr=a.astype(object)
        else:arr=a
        return arr*num,den
    lows=[]; highs=[]
    for a in (vlo,vhi):
        for b in (x,y):
            num,den=mul(a,b)
            low=num//den; high=-((-num)//den)
            assert min(int(low.min()),int(high.min()))> -2**60
            assert max(int(low.max()),int(high.max()))<2**60
            lows.append(np.asarray(low,dtype=np.int64))
            highs.append(np.asarray(high,dtype=np.int64))
    return np.minimum.reduce(lows),np.maximum.reduce(highs)

