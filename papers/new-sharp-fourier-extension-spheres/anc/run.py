from cover import *
import time
def tree(obj,l,r,cs):
    ok,row=obj.point(l,r,cs)
    if ok: print('PASS',*row,flush=True)
    elif r-l==1: print('REFUSED',*row,flush=True)
    else:
        mid=(l+r)//2
        tree(obj,l,mid,cs)
        tree(obj,mid,r,cs)
def low(d):
    # extend first-lobe end somewhat to improve Holder tails
    if d==8: return 32,65,11,F('8.65')
    if d<=12: return 20,56,11,F(d,2)+F('4.55')
    if d<=20: return 14,52,11,F(d,2)+F('4.1')
    if d<=31: return 10,44,12,F(d,2)+F('3')
    return 8,46,13,F(d,2)+F(3,2)
def run(d,cs=None):
    start=time.time()
    s,B,J,T=low(d)
    print('BUILD',d,s,B,J,T,flush=True)
    obj=Checker(Sphere(d,F(1,s),J,B,T))
    print('GRID',d,obj.S.coreN,obj.S.cut,flush=True)
    l=600
    while l<qend(d):
        r=min(700 if l==600 else l+l//6,qend(d))
        tree(obj,l,r,cs if cs is not None else [65,45,20,10,5,2,1,0])
        l=r
    print('END',d,time.time()-start,flush=True)
if __name__=='__main__':
    assert __debug__
    for d in range(int(sys.argv[1]),int(sys.argv[2])+1): run(d)
