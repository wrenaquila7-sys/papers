"""Runs of the two programs for 12 <= n <= 21 with the settings used for the paper (see README.txt).

  python3 run2.py arb 12        arb2/certB.py for n = 12       (needs python-flint and numpy)
  python3 run2.py stdlib 12     stdlib2/verify_sn.py for n = 12   (Python standard library only)
  python3 run2.py arb           all n = 12, ..., 21, one after the other (also: python3 run2.py stdlib)

This file only builds the command line for each n and starts the program with the interpreter that runs this file.  A run has
succeeded if its last lines say ALL INEQUALITIES VERIFIED and the exit status is 0.  The stdlib program keeps exact projection
data in the folder pat next to this file, which is made here.  README.txt says what is checked."""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
# right end s_n of the range of s = sin^2 r for each n; every s_n is larger than 1 - 1/n
S_N = {12: '23/25', 13: '37/40', 14: '93/100', 15: '187/200', 16: '47/50', 17: '377/400', 18: '379/400', 19: '19/20',
       20: '381/400', 21: '191/200'}
ARB_COMMON = ['--prec', '160', '--Z', '12', '--sub', '2', '--width', '1/100', '--group', '16']
ARB_LOW = ARB_COMMON + ['--split', '0.8', '--width2', '1/200', '--group2', '4']
ARB_HIGH = ARB_COMMON + ['--split', '0.75', '--width2', '1/400', '--group2', '2', '--ns', '8000', '--nchi', '80']
STD_COMMON = ['--band=1/100', '--group=16', '--ref=4', '--ncell=8000', '--nu_full=1']
STD_LOW = STD_COMMON + ['--split=4/5', '--band2=1/200', '--group2=4', '--ref2=2', '--ncell2=16000']
STD_HIGH = STD_COMMON + ['--split=3/4', '--band2=1/400', '--group2=2', '--ref2=1', '--ncell2=64000']


def command(mode, n):
    if mode == 'arb':
        extra = ARB_LOW if n <= 18 else ARB_HIGH + ['--refden', '1000' if n <= 20 else '2000']
        return [sys.executable, '-I', '-B', os.path.join(HERE, 'arb2', 'certB.py'), str(n), '2/5', S_N[n]] + extra
    if mode == 'stdlib':
        os.makedirs(os.path.join(HERE, 'pat'), exist_ok=True)
        extra = STD_LOW if n <= 18 else STD_HIGH
        return [sys.executable, '-I', '-S', '-B', os.path.join(HERE, 'stdlib2', 'verify_sn.py'), str(n), '2/5', S_N[n]] + extra
    raise SystemExit(__doc__)


if __name__ == '__main__':
    if len(sys.argv) < 2 or sys.argv[1] not in ('arb', 'stdlib'):
        raise SystemExit(__doc__)
    dims = [int(x) for x in sys.argv[2:]] or sorted(S_N)
    for n in dims:
        cmd = command(sys.argv[1], n)
        print('run2:', ' '.join(cmd[1:]), flush=True)
        rc = subprocess.call(cmd)
        if rc != 0:
            raise SystemExit('run2: n = %d ended with exit status %d: NOT VERIFIED' % (n, rc))
    print('run2: every run ended with exit status 0 for n in', dims)
