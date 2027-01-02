from extras import *
def dosub(d,mode=0):
    start=time.time()
    obj=build(d,mode)
    print('GRID',d,len(obj.S.wts),obj.S.coreN,mode,flush=True)
    def step(l,r):
        assert r>l
        ok,row=obj.sub(l,r)
        if ok: print('PASS',*row,flush=True)
        elif r-l<=F(1,500): print('REFUSED',*row,flush=True)
        else:
            mid=(l+r)/2
            step(l,mid)
            step(mid,r)
    x=qmin(d)
    l=F(x,100)
    grid=[x+1,x+4,x+10,x+22]
    w=(30 if d<100 else 24 if d<200 else 16)
    for j in sorted(set(grid+[500,600]+list(range(x+22+w,600,w)))):
        r=F(j,100)
        if l<r<=6:
            step(l,r)
            l=r
    assert l==6
    print('END',d,time.time()-start,flush=True)
if __name__=='__main__':
    assert __debug__
    for d in range(int(sys.argv[1]),int(sys.argv[2])+1):
        dosub(d)
