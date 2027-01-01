"""Run both enumerations, the arithmetic checks and three negative controls."""
from pathlib import Path
from subprocess import PIPE, Popen
import sys

if not __debug__:
    raise RuntimeError('Assertions must be on')
if sys.version_info < (3, 10):
    raise RuntimeError('Use Python 3.10 or later')

HERE = Path(__file__).resolve().parent


def run(program, last, control=None):
    args = [sys.executable, '-B', '-u', program]
    expected = 0
    if control:
        args.append(control)
        expected = 1
    with Popen(args, cwd=HERE, stdout=PIPE, text=True) as child:
        lines = []
        for line in child.stdout:
            lines.append(line.rstrip())
            if not control:
                print(lines[-1], flush=True)
    failures = [s for s in lines if s.startswith('FAIL')]
    if (child.returncode != expected or lines[-1:] != [last]
            or failures != ([last] if control else [])):
        raise SystemExit(f'Unexpected result for {program} {control or ""} '
                         f'(status {child.returncode}, last lines {lines[-3:]})')
    if control:
        print('Expected', control, last, flush=True)


if __name__ == '__main__':
    run('arithmetic.py', 'Arithmetic PASS')
    run('parity.py', 'Parity PASS for 29 triples, 4 5 5 by the triangle argument')
    run('columns.py', 'Columns PASS')
    run('parity.py', 'FAIL parity at 5 5 5', 'control-boost')
    run('columns.py', 'FAIL cost at interior maximum', 'control-cost')
    run('columns.py', 'FAIL face determinant at 4152051 3168771', 'control-target')
    print('Verification and three controls PASS')
