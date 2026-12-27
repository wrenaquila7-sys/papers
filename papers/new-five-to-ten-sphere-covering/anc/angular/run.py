"""Angular and small-radius certificates. Run with assertions enabled."""
from pathlib import Path
import os, sys, subprocess as sp, tempfile
assert __debug__
base=Path(__file__).resolve().parent
tasks={
    'calib':('res',192,[],[160,12],'price2',[96,10,24,1,4],[96,10,24,12,0]),
    'wider':('res',224,[],[160,24,2],'price3',[80,50,32,1,5],[160,100,48,40,0]),
    'reach':('res80',256,[180,32,1,8],[160,40,1],'price3',[80,72,32,1,5],[160,144,64,40,0])
}
def call(args,expected=0):
    p=sp.run(list(map(str,args)),stdout=sp.PIPE,text=True)
    print(p.stdout,end='',flush=True)
    if p.returncode!=expected:
        raise SystemExit('unexpected exit status %d'%p.returncode)
    return p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ''
def run(name,tmp):
    folder=base/name
    if name=='left':
        folder=base
    def build(prog):
        source=(base if prog=='matched_tail' else folder)/(prog+'.cpp')
        call([os.environ.get('CXX','g++'),'-I',folder,'-O3','-std=c++17','-ffp-contract=off',
              '-fno-fast-math','-o',tmp/prog,source])
    def test(prog,args=(),fail=False):
        print(name,prog,*args,flush=True)
        last=call([tmp/prog,*args],int(fail))
        assert last.endswith('REFUSED' if fail else 'PASS')
    if name=='left':
        build('left')
        assert call([tmp/'left'])=='control refused eightfold volume cost'
        print('PASS')
        return
    res,m,b,t,price,p,short=tasks[name]
    print(name,'series bounds',flush=True)
    call([sys.executable,'-I','-S','-B',folder/'bounds.py'])
    for prog in [res,'basic','tails',price,'count','matched_tail']:
        build(prog)
    test(res,[m])
    test('basic',b)
    test('tails',t)
    test(price,p)
    test('count')
    if name=='reach':
        build('endpoint')
        for i in (0,1):
            test('endpoint',[35,50000,i],bool(i))
    for prog,sample in ((res,[6 if name=='reach' else 4]),(price,short)):
        test(prog,sample)
        test(prog,sample+['control'],True)
    call([tmp/'matched_tail'])
    print(name,'PASS including controls')
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        for name in sys.argv[1:] or ['left',*tasks]:
            run(name,Path(tmp))
