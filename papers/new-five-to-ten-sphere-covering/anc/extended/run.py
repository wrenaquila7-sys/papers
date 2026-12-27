"""Run the extended finite certificates, or check the union from the archived records."""
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess
import sys

assert __debug__, "assertions required"
base=Path(__file__).resolve().parent
jobs=("A22 A23 A24 A25 E26 A27 E28 E29 E30 B31 P31 C32 C33 D33 "
      "C34 D34 P34 F34 R35 R36 R37 R38 R39 R40").split()
fail={"B31":(1421,1),"C33":(1404,3),"C34":(1400,2),"D34":(1407,2),"P34":(1411,6)}
def settings(job):
    assert job in jobs
    n=int(job[1:])
    first=job[0]
    a,b={'A':('13/25',str(400-416//n)+'/400'),'E':('2/5',str({26:385,28:386}.get(n,387))+'/400'),
         'B':('13/25','15/16'),'P':('1421/1600','1422/1600') if n==31 else ('1407/1600','1412/1600'),
         'C':('13/25',str(400-1600//n)+'/400'),'D':('173/200',str(400-1600//n)+'/400'),
         'F':('1411/1600','1412/1600'),'R':('61/100',str(400-2400//n)+'/400')}[first]
    chi={'P':160 if n==31 else 320,'D':160,'F':640}.get(first,40 if n<=26 else (60 if n>=37 else 80))
    ref=2 if n<=26 or n>=37 else 1
    cells=16000 if n<=26 else (32000 if n<=30 or n>=37 else 48000)
    prec=260 if n<=26 else 320 if n<=30 else 340 if n==31 else 370 if n<=34 else 390 if n<=36 else 400 if n<=38 else 420
    order=250 if n<=25 else 260 if n==26 else prec-20
    extra=[] if n<=30 else (['--target=0.004'] if first=='B' else ['--target=0.002','--stop=1'])
    return n,F(a),F(b),chi,ref,cells,prec,order,extra

def replay(job):
    n,a,b,chi,ref,cells,prec,order,extra=settings(job)
    args=[sys.executable,'-I','-S','-B','-u','solver/verify_ext.py',str(n),str(a),str(b),
          '--zones=1',f'--nchi={chi}',f'--ref={ref}',f'--ncell={cells}',f'--prec={prec}',f'--J={order}']+extra
    print(job, *args[1:],flush=True)
    p=subprocess.run(args,cwd=base,stdout=subprocess.PIPE,text=True)
    print(p.stdout,flush=True)
    assert p.returncode==int(job in fail),(job,p.returncode)
    return p.stdout.replace(chr(59),',')

def lattice(s):
    x=1600*F(s)
    i=round(x)
    assert abs(i-x)<=F(81,10000),s
    return i

def read(job,text):
    n,lo,hi,chi,ref,cells,prec,order,extra=settings(job)
    pre=(f'stdlib certificate, EXTENDED method: n = {n} (S^{n-1}), s in [{lo}, {hi}], bands 1/400, '
         f's_M cells 1/3200, chi 1/{chi}, mesh 1/4000, refs {ref}/4000, s cells 1/{cells}, jets of order 8, '
         f'numerators per 2 cells, bootstrap on, sharp Theta on, quartic by graph, {prec} bits')
    assert text.splitlines()[0]==pre,job
    for item in ['97 pairs proved','equal to iv.py on 20000 random pairs','perturbed pairs refused 194 of 194',
                 '(with a certified witness 194)','15 types, counts and closed formulas identified',
                 '5 types identified','control with entry sum != 0 differs']:
        assert item in text,(job,item)
    good=[]
    bad=[]
    end=lo*1600
    for line in text.splitlines():
        if not line.startswith(' band '):
            continue
        m=re.match(r' band \[([0-9.]+), ([0-9.]+)\] refs .*delta [0-9.]+\.\.([0-9.]+) .*margin ([-0-9.]+) ',line)
        assert m,line
        a,b=lattice(m[1]),lattice(m[2])
        assert end==a and a<b<=hi*1600 and F(m[3])<F(48,1000),line
        end=b
        if 'FAILS' in line:
            assert b==a+1 and F(m[4])<=0
            bad.append((a,int(re.search(r'FAILS on (\d+)',line)[1])))
        else:
            assert F(m[4])>0
            good.append((a,b,job,F(m[4])))
    assert bad==([fail[job]] if job in fail else []),job
    assert end==1600*hi or (bad and end==bad[0][0]+1 and ' STOP at the first refused band' in text)
    final=[s for s in text.splitlines() if '(extended method):' in s]
    assert len(final)==1
    status=f'REFUSED: {bad[0][1]} of' if bad else 'ALL INEQUALITIES VERIFIED'
    assert f'n = {n} (extended method): {status}' in final[0]
    m=re.search(r' on \[([^,]+), ([^]]+)\], (\d+) bands, checks (\d+),',final[0])
    assert F(m[1])==lo and F(m[2])==F(end,1600) and int(m[3])==len(good)+len(bad)
    return good,int(m[4])

def covers(n,rows,drop=None):
    left=976 if n>=35 else 832
    K=F(26,25) if n<=30 else F(80089,40000) if n==31 else F(4) if n<=34 else F(2401,400)
    # Require the exact endpoint of Lemma 30 as well as its join.
    numer=416 if n<=30 else 1600 if n<=34 else 2400
    right=1500 if n==31 else 1600-4*(numer//n)
    assert right>=1600*(1-K/n)
    for a,b,job,_ in sorted(rows):
        if job!=drop and a<=left:
            left=max(left,b)
    return left>=right

def main():
    wanted=sys.argv[1:]
    if wanted==['all']:
        wanted=jobs
    if wanted==['audit']:
        wanted=[]
    if not sys.argv[1:] or not set(wanted)<=set(jobs):
        raise SystemExit('supply audit, all, or one or more of '+', '.join(jobs))
    rows={n:[] for n in range(22,41)}
    total=0
    for job in jobs:
        data=replay(job) if job in wanted else (base/'records'/(job+'.txt')).read_text()
        g,count=read(job,data)
        rows[int(job[1:])].extend(g)
        total+=count
    for n,g in rows.items():
        assert covers(n,g),n
        print(n,'accepted',len(g),'through',F(max(b for a,b,j,r in g),1600),
              'least displayed margin',float(min(r for a,b,j,r in g)))
    for job in ['P31','D33','D34','P34','F34']:
        n=int(job[1:])
        assert not covers(n,rows[n],job)
        print('omission detected:',job)
    print('accepted bands',sum(map(len,rows.values())),'terminal checks including refused bands',total)
    print('PASS, recomputed',len(wanted),'of',len(jobs),'runs')
if __name__=='__main__':
    main()
