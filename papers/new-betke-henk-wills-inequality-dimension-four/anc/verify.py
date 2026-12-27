"""Portable replay for trees.gz, with only the Python standard library.

Read one tree per model in preorder. B i k splits coordinate i at k.
L r w ... sums inequalities r with nonnegative integer weights w.
Indices start at 0. The objective is tested against 1 with scale 10**9.
"""
from gzip import open as gzopen
from sys import argv
from itertools import combinations_with_replacement
from io import StringIO
from pathlib import Path
from shadows import projections
from cross import build
from columns import model

def verify(stream,M):
    def visit(lo,hi):
        line=stream.readline().split()
        assert line
        fields=list(map(int,line[1:]))
        if line[0]=='B':
            i,k=fields
            assert 0<=i<len(lo) and lo[i]<=k<hi[i]
            new_hi=hi.copy();new_hi[i]=k
            new_lo=lo.copy();new_lo[i]=k+1
            return 1+visit(lo,new_hi)+visit(new_lo,hi)
        assert line[0]=='L' and not len(fields)%2
        A=[0]*len(lo)
        b=0
        for r,t in zip(fields[::2],fields[1::2]):
            assert t>=0 and 0<=r<len(M.rows)
            v,rhs=M.rows[r]
            b+=rhs*t
            for j,z in v:A[j]+=z*t
        for j,c in enumerate(M.obj):
            diff=10**9*c-A[j]
            b+=max(lo[j]*diff,hi[j]*diff)
        assert b<10**9
        return 1
    return visit(M.lo,M.hi)

def control(M):
    for bad in ('L\n','B 0 531\n','L 0 -1\n'):
        try:verify(StringIO(bad),M)
        except AssertionError:pass
        else:raise AssertionError("invalid tree was accepted")
    print("rejected empty multiplier list, invalid split and negative weight")

def run(path):
    if not __debug__:raise RuntimeError("enable assertions")
    tests=nodes=rows=0
    with gzopen(path,'rt',encoding='ascii') as stream:
        types=[(4,1,(2,3)),(4,2,(3,3)),(5,1,(2,4)),(5,1,(3,3)),(5,2,(3,4)),(5,2,(4,4)),(5,3,(4,4))]
        for q,n,w in types:
            T=[(0,0),(q*n,0),(0,q)]
            R,_,C=projections(q,T,{w},25 if q==4 else 40)
            G={(n*i,j) for i in range(q+1) for j in range(q+1-i)}
            for X in C:
                M=model(q,X,G,R,20 if q==4 else 35,q**3,2,1)
                if not tests:control(M)
                rows+=len(M.rows)
                nodes+=verify(stream,M)
                tests+=1
            print(q,'triangle',n,w,len(C),'verified',flush=True)
        assert tests==146+842
        for a,b in combinations_with_replacement(range(3),2):
            R,C,_=build(a,b)
            for X in C:
                M=model(5,X,set(),R,35,125,24,13)
                rows+=len(M.rows)
                nodes+=verify(stream,M)
                tests+=1
            print(5,'cross',a,b,len(C),'verified',flush=True)
        assert stream.read()==''
    assert tests==146+842+7206 and rows==7878746
    print('constructed',rows,'rows')
    print('verified',tests,'integer models and',nodes,'nodes')
if __name__=='__main__':run(argv[1] if len(argv)>1 else Path(__file__).with_name('trees.gz'))
