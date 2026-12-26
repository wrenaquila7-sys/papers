"""The local comparison for n = 5 (the sphere S^4) for sin^2 r <= 22/25, with the two programs for n = 6, ..., 11.

  python3 -I -B n5.py arb       replay.py          (needs python-flint and numpy)
  python3 -I -S n5.py stdlib    stdlib/verify.py   (Python standard library only)

The programs are not changed.  Each is run twice for n = 5, with an entry for n = 5 put into its table CONFIG and its first
band end S_LO set:
  bands of width 1/40 from 2/5 to 7/8        (mesh 1/1000, 2000 cells of s per unit, cells of s_M of width 1/200)
  bands of width 1/1000 from 7/8 to 22/25    (mesh 1/4000, 8000 cells of s per unit, cells of s_M of width 1/1600)
Only choice (i) of the remainder lemma is used.  A failed check raises an AssertionError.  The run has succeeded if its last
line says ALL INEQUALITIES VERIFIED.  Do not run with python -O."""
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
PARTS = ((F(2, 5), (F(7, 8), 1000, F(1, 40), 2000, F(1, 200))),
         (F(7, 8), (F(22, 25), 4000, F(1, 1000), 8000, F(1, 1600))))

if __name__ == '__main__':
    assert __debug__, 'do not run with -O'
    mode = sys.argv[1] if len(sys.argv) == 2 else ''
    if mode == 'arb':
        sys.path.insert(0, HERE)
        import replay as prog
    elif mode == 'stdlib':
        sys.path.insert(0, os.path.join(HERE, 'stdlib'))
        import verify as prog
    else:
        raise SystemExit(__doc__)
    assert prog.S_LO == F(2, 5) and 5 not in prog.CONFIG
    rows = []
    for s_lo, config in PARTS:
        prog.S_LO = s_lo
        prog.CONFIG[5] = config
        print('n5: bands from %s to %s, configuration %s' % (s_lo, config[0], tuple(str(x) for x in config)), flush=True)
        rows.append(prog.run(5))
        sys.stdout.flush()
    assert PARTS[0][1][0] == PARTS[1][0]
    print('ALL INEQUALITIES VERIFIED for n = 5 and 2/5 <= s <= 22/25 (%s)' % mode)
