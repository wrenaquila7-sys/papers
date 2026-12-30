#!/usr/bin/env python3
"""Verify log accounting or rebuild and repeat selected finite checks."""
import argparse,hashlib,os,re,resource,subprocess,tempfile
from pathlib import Path
from dataclasses import dataclass

root=Path(__file__).resolve().parent
os.chdir(root)
if not __debug__: raise RuntimeError("Run with Python assertions enabled")
if os.nice(0)<10: os.nice(10-os.nice(0))
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[key]='1'
os.environ.update(TMPDIR=str(root),LC_ALL='C')
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
limit=3840*(1<<20)
current,hard=resource.getrlimit(resource.RLIMIT_AS)
if current==resource.RLIM_INFINITY or limit<current:
    resource.setrlimit(resource.RLIMIT_AS,(limit,hard))
data=Path('../stage2/repair/opp2.dat').read_bytes()
assert hashlib.sha256(data).hexdigest()=='a4da085fbf4aeb02d164c54a301bb2f1bafc5631415f92a3a8826484574130e7'
assert len(data.split())==42*15
baseline=Path('../stage1/equal/safe6.dat').read_bytes()
assert hashlib.sha256(baseline).hexdigest()=='9c7cfab8fd143ffb88e0a954c0764111f92b51d0c8065492ec1dfb1064a82ee0'
assert len(baseline.split())==42*15
assert [(i,a,b)for i,(a,b)in enumerate(zip(baseline.split(),data.split()))if a!=b]==[(25*15+10,b'-2671318',b'-2911318')]
assert 2*707106**2 < 10**12 < 2*707107**2

@dataclass(frozen=True)
class Run:
    k:int
    u:int
    v:int
    code:str
    n:int
    h:int
    q:str
    sec:float
    visits:int
    cells:int
    bits:int
    layers:int
    log:str
    @classmethod
    def parse(cls,line):
        k,u,v,code,n,h,q,s,w,c,b,l,p=line.split()
        return cls(int(k),int(u),int(v),code,int(n),int(h),q,float(s),int(w),int(c),int(b),int(l),p)
    @property
    def source(self):
        name="show.cpp" if ".trace_" in self.log else "cert.cpp"
        return Path(self.code)/name
    def verify(self,log,old=True):
        assert self.source.is_file()
        z=log.splitlines()
        if self.code in fixed:
            assert self.log==f'r4/logs/{self.code}_{self.u}_{self.v}.log'
            if old:assert z.pop()=='exit=0'
        assert z[0]==f'axis {self.u} {self.v} millionths n {self.n} h {self.h} goal 0'
        assert (self.code in ('even','offset','bracket','shelf','../stage2/even'))==(self.k==4)
        if self.code=='offset':
            assert 0<=int(self.q)<8 and z[1]==f'shift {self.q} eighths'
        else: assert self.q=='-' and z[1]=='activity'
        assert z[-2].startswith(('  cells 0 links 0 ','computed 0 links 0 '))
        ending=re.fullmatch(r'PASS axis (\d+) (\d+) visits (\d+) wedges (\d+) links (\d+) sec (\d+\.\d+)',z[-1])
        assert ending and tuple(map(int,ending.groups()[:-1]))==(self.u,self.v,self.visits,self.cells,self.bits)
        if old: assert float(ending[6])==self.sec
        costs=[tuple(map(int,m)) for m in re.findall(r'^computed (\d+) links (\d+) ',log,re.M)]
        assert len(costs)==self.layers==sum(x.startswith('N ')for x in z)
        assert tuple(map(sum,zip(*costs)))==(self.cells,self.bits)
        assert sum(x.startswith(('  cells 0 links 0 ','computed 0 links 0 ')) for x in z)==1+sum(x.startswith('axis split ')for x in z)
        assert sum(x.startswith('PASS ')for x in z)==1
        return z[-1]

def intervals(rows,start,end):
    high=start
    out=[]
    for r in rows:
        assert start<=r.u<r.v<=end
        if high<r.u:out.append((high,r.u))
        high=max(high,r.v)
    if high<end:out.append((high,end))
    return out

band=Run.parse('4 912860 912880 ../stage2/even 64 10 - 330.23 13826300 12834273 17779209 9 ../stage2/even/logs/912860-912880.log')
fixed={'crisp','keen','pace','roomy'}
def records():
    rows=[]
    band.verify(Path(band.log).read_text())
    for k in (4,6):
        rec=[Run.parse(l) for l in Path('manifest'+str(k)).read_text().splitlines()]
        assert all(r.k==k for r in rec) and [r.u for r in rec]==sorted(r.u for r in rec)
        for r in rec:r.verify(Path(r.log).read_text())
        assert len(set(r.log for r in rec))==len(rec)
        if k==4:
            assert intervals(rec,707106,950000)==[(band.u,band.v)]
            assert not intervals(sorted(rec+[band],key=lambda r:r.u),707106,950000)
            holes=[]
        else:
            holes=intervals(rec,707106,897000)
            assert not holes,('unproved six intervals',holes)
        print(k,'new runs',len(rec),'cells',sum(r.cells for r in rec),'seconds',round(sum(r.sec for r in rec),2),'remaining',holes,flush=True)
        rows.extend(rec)
    assert 3*926**2==2*1286214 and 3*950**2==2*1353750
    more=[Run.parse(l) for l in Path('manifestG').read_text().splitlines()]
    assert all(r.k==4 and r.code=='shelf' for r in more) and all(r.code!='shelf' for r in rows)
    assert not intervals(more,922000,950000)
    for r in more:r.verify(Path(r.log).read_text())
    print('Final allocation',len(more),'extra runs','cells',sum(r.cells for r in more),'seconds',round(sum(r.sec for r in more),2))
    assert 3*922**2==2*1275126
    for path,expected,log,args in scalar:
        verify_scalar(Path(log).read_text(),expected)
    assert [(r.u,r.v,r.code,r.n,r.h) for r in rows if r.code in fixed]==[
        (732000,735000,'crisp',38,6),(735000,738000,'crisp',38,6),
        (738000,741000,'crisp',38,6),(741000,745000,'roomy',36,7),
        (745000,749000,'keen',38,6),(749000,753000,'keen',38,6),(757000,760000,'pace',38,6)]
    assert not Path('manifestX').exists()
    final4=sorted([r for r in rows if r.k==4 and r.u<922000]+[band]+more,key=lambda r:r.u)
    assert not intervals(final4,707106,950000)
    print('Final four, using original only below .922 and including band',len(final4),
          'runs, cells',sum(r.cells for r in final4),'seconds',round(sum(r.sec for r in final4),2))
    return rows+more

scalar=[
    (Path('audit/zero.cpp'), ('ZERO',21975,35,9,1291,9688),'audit/zero.log',[]),
    (Path('reserve/check.cpp'), ('RESERVE',206677,38,910,9239,93190),'reserve/high.log',[]),
    (Path('slack/m20.cpp'), ('SLACK',436917,51,926,2315,215218),'slack/m20.log',[]),
    (Path('tiny/m45.cpp'), ('TINY',2291,28,4,167,975),'tiny/m45.log',[]),
    (Path('ramp/check.cpp'), ('RAMP',159347,52,39,7730,71905),'ramp/200.log',['200']),
    (Path('ramp/central.cpp'), ('RAMP',219199,54,41,11070,98489),'ramp/c300.log',['300']),
]

def verify_scalar(text,expected):
    s=text.rstrip().splitlines()[-1].split()
    assert s[1]=='nodes' and s[3]=='depth' and s[5]=='sec' and s[7]=='leaves'
    assert (s[0],int(s[2]),int(s[4]),*map(int,s[8:]))==expected
    assert 2*sum(expected[3:])==1+expected[1]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--degree',type=int,choices=[4,6])
    p.add_argument('--left',type=int)
    p.add_argument('--program',help='select one program, e.g. shelf')
    p.add_argument('--scalar',action='store_true',help='repeat only the standalone scalar surplus checks')
    p.add_argument('--band' ,action='store_true',help='repeat the previous four band alone')
    p.add_argument('--check-only',action='store_true',help='check accounting, without repeating computation')
    a=p.parse_args()
    rows=records()
    if a.check_only:raise SystemExit()
    subset=[r for r in ([band] if a.band else rows) if a.degree in (None,r.k) and a.left in (None,r.u) and a.program in (None,r.code)]
    if not subset:p.error('No matching interval')
    with tempfile.TemporaryDirectory(dir=root,prefix='replay-') as tmp:
        if a.scalar or any(r.code in ('twin','leaf','bank','extend','ridge','cheap','facet','swift','firm','slice','pack','crisp','keen','pace','roomy','thin') for r in subset):
            for path,expected,log,args in scalar:
                prog=Path(tmp)/'scalar'
                subprocess.run(['sh','build',str(path),str(prog)],check=True)
                check=subprocess.run([prog,*args],stdout=subprocess.PIPE,check=True)
                msg=check.stdout.decode('ascii')
                verify_scalar(msg,expected)
                print(msg,end='',flush=True)
            if a.scalar:raise SystemExit()
        binaries={}
        for r in subset:
            if r.source not in binaries:
                prog=Path(tmp)/str(len(binaries))
                subprocess.run(['sh','build',str(r.source),str(prog)],check=True)
                binaries[r.source]=prog
            print('replaying',r.log,flush=True)
            cmd=[binaries[r.source],str(r.u),str(r.v),str(r.n),str(r.h)]+([r.q] if r.q!='-' else [])
            check=subprocess.run(cmd,input=baseline if r==band else data,stdout=subprocess.PIPE,check=True)
            print(r.verify(check.stdout.decode('ascii'),False),flush=True)
