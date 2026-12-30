"""Replay any closed free-gap interval in manifest. Serial by default."""
from pathlib import Path
import sys,os,subprocess as sp,resource
here=Path(__file__).resolve().parent
os.chdir(here)
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
if os.nice(0)<10:os.nice(10-os.nice(0))
os.environ.update(TMPDIR=str(here),OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
mode='repair' if '--repair' in sys.argv else 'even' if '--even' in sys.argv else '.'
folder=Path(mode)/'replay'
folder.mkdir(exist_ok=True)
def build(name):
    file=Path('speed/first.cpp') if name=='first' else Path(name)/'cert.cpp'
    program=folder/name
    sp.run(['g++','-std=c++20','-O3','-Wall','-Wextra','-march=native','-mprefer-vector-width=512',
            '-fsanitize=signed-integer-overflow','-fsanitize-undefined-trap-on-error',str(file),'-o',str(program)],check=True)
    return program
built={}
which=set(sys.argv[1:])-{'--repair','--even'}
all_rows=[line.split() for line in (Path(mode)/'manifest').read_text().splitlines() if line.strip()]
assert all_rows and which<=set(row[1] for row in all_rows)
for name,lo,hi,n,h in all_rows:
    if which and lo not in which:continue
    if name not in built:built[name]=build(name)
    path=folder/f'{lo}-{hi}.log'
    print('checking',lo,hi,name,flush=True)
    with path.open('wb') as f,open('repair/opp2.dat' if mode=='repair' else '../stage1/equal/safe6.dat','rb') as data:
        sp.run([str(built[name]),lo,hi,n,h],stdin=data,stdout=f,check=True)
    v=path.read_text().replace(r'\n','\n').splitlines()
    assert v[-1].startswith(f'PASS axis {lo} {hi} ')
    assert v[-2].startswith('  cells 0 links 0') or v[-2].startswith('computed 0 links 0')
    print(v[-1],flush=True)
