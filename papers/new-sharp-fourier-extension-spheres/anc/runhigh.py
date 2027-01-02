from high import *
def run_high(d):
    t=time.time()
    s=5 if d<80 else 3 if d<200 else 2
    B=d//2+36
    obj=big(d,s,B)
    print('GRID',d,s,B,obj.S.coreN,len(obj.S.m2),flush=True)
    l=600
    while l<qend(d):
        r=min(qend(d),l+(50 if l<800 else l//7))
        tree(obj,l,r,[0,4,8,12,20,30,40])
        l=r
    print('END',d,time.time()-t,flush=True)
if __name__=='__main__':
    assert __debug__
    for d in range(int(sys.argv[1]),int(sys.argv[2])+1):
        run_high(d)
