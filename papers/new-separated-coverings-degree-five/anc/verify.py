"""Build and run every finite check of the paper, then the negative controls.

Run from any directory:  python3 verify.py
Requirements: Python 3.10 or later with python-flint, and g++ with C++20 and
__int128. Exit status 0 and the final PASS line mean that every check passed
with the expected counts and that every control failed in the expected way.
"""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from resource import RLIMIT_CORE, RUSAGE_CHILDREN, getrlimit, getrusage, setrlimit
import os
import re
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise SystemExit('Assertions must be enabled')
if sys.version_info < (3, 10):
    raise SystemExit('Use Python 3.10 or later')

HERE = Path(__file__).resolve().parent
CXX = ['g++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-ftrapv']
PY = [sys.executable, '-B', '-u']
ENV = {k: v for k, v in os.environ.items() if k != 'PYTHONOPTIMIZE'}
INPUTS = ['table.dat', 'fixed.h', 'jet.h', 'weights.h', 'local.h', 'prove.cpp', 'charge.cpp',
          'near.py', 'example.py', 'regular.py', 'phase.py', 'square.py', 'rectangle.py', 'domain.py',
          'phases/BCC.dat', 'phases/A15.dat', 'phases/C15.dat']

# Python checks: script, arguments, required start of the last output line.
PYTHON = [
    ('domain.py', [], 'h,H at equality ['),
    ('square.py', [], 'square side, limiting squared radii ['),
    ('rectangle.py', [], 'regular p, q ['),
    ('example.py', [], 's [0.764'),
    ('regular.py', [], 'regular tetrahedron PASS'),
    ('phase.py', [], ' C J E 136 8 0 balance 2016'),
    ('near.py', ['table.dat'], 'row gaps ['),
]
PHASE_LINES = [' C J E 0 0 0 balance 0', ' C J E 30 24 32 balance 3532', ' C J E 136 8 0 balance 2016']

# Interval trees: name, source, flags, first line, (nodes, depth, three leaf counters, direct leaves).
BASE = ['-DMINLEN=650']
TREES = [
    ('local', 'prove.cpp', BASE, 'MINLEN=650 seven=0',
     (1324703, 99, 3648, 798, 654575, 3331)),
    ('seven', 'prove.cpp', BASE + ['-DCHECK_SEVEN'], 'MINLEN=650 seven=1',
     (167145, 46, 1450, 2556, 74514, 5053)),
    ('short750', 'charge.cpp', BASE + ['-DLOW_MAX=750', '-DHIGH_MIN=1501', '-DFLOOR=4'],
     'MINLEN=650 LOW_MAX=750 HIGH_MIN=1501 FLOOR=4',
     (465933, 69, 8612, 25967, 194791, 3597)),
    ('five', 'charge.cpp', BASE + ['-DLOW_MAX=1501', '-DHIGH_MIN=0', '-DFLOOR=-110', '-DFIVE_ONLY'],
     'MINLEN=650 LOW_MAX=1501 HIGH_MIN=0 FLOOR=-110 FIVE_ONLY',
     (105159, 39, 376, 0, 51205, 999)),
    ('six', 'charge.cpp', BASE + ['-DLOW_MAX=1501', '-DHIGH_MIN=0', '-DFLOOR=-220'],
     'MINLEN=650 LOW_MAX=1501 HIGH_MIN=0 FLOOR=-220',
     (32475, 29, 100, 0, 15695, 443)),
    ('short763', 'charge.cpp', BASE + ['-DLOW_MAX=763', '-DHIGH_MIN=1501', '-DFLOOR=0', '-DTILT'],
     'MINLEN=650 LOW_MAX=763 HIGH_MIN=1501 FLOOR=0 TILT',
     (333635, 50, 5295, 7102, 151090, 3331)),
    ('long1200', 'charge.cpp', BASE + ['-DLOW_MAX=649', '-DHIGH_MIN=1200', '-DFLOOR=0', '-DTILT'],
     'MINLEN=650 LOW_MAX=649 HIGH_MIN=1200 FLOOR=0 TILT',
     (1075581, 99, 3848, 9935, 520677, 3331)),
    ('three-bounds', 'charge.cpp',
     BASE + ['-DLOW_MAX=750', '-DHIGH_MIN=1501', '-DFLOOR=440', '-DTILT', '-DFOUR_SHORT'],
     'MINLEN=650 LOW_MAX=750 HIGH_MIN=1501 FLOOR=440 TILT FOUR_SHORT',
     (9335, 34, 123, 2460, 2085, 0)),
]

# Controls on the trees: name, source, flags, table edit (knot, column, change) or None,
# expected STOP line, (nodes, depth, three leaf counters, direct leaves) of the INCOMPLETE run.
# Table columns: knot, g3, g4, g4', g4'', g5, g5', g6, g7, weights in units of 10^-6.
CONTROL_TREES = [
    ('control-table-tree', 'prove.cpp', BASE, (12000, 3, -10000),
     'STOP level 123 [599120855331420,599121093750000] [300943830,383413727] [0,548362731] '
     '[0,546285592] [0,386282247] [-1041543483736,-1041054725649]',
     (288525, 123, 2559, 0, 138326, 3331)),
    ('control-five-fives', 'charge.cpp', BASE + ['-DLOW_MAX=1501', '-DHIGH_MIN=0', '-DFLOOR=0', '-DFIVE_ONLY'], None,
     'STOP level 123 [859374761581420,859375000000000] [4323042896932,4323136076284] '
     '[37843108177183,37843465805052] [0,323186915] [0,366459516] [-119531857967377,-119531250000000]',
     (993131, 123, 3045, 798, 489353, 3331)),
    ('control-cut-764', 'charge.cpp', BASE + ['-DLOW_MAX=764', '-DHIGH_MIN=1501', '-DFLOOR=0', '-DTILT'], None,
     'STOP level 123 [919799685478210,919799745082855] [7686500553489,7686516988313] '
     '[98013362636897,98013513482973] [0,172750672] [0,91614879] [-161178532433852,-161178360122904]',
     (266773, 123, 3703, 5219, 121092, 3331)),
    ('control-short750-floor12', 'charge.cpp', BASE + ['-DLOW_MAX=750', '-DHIGH_MIN=1501', '-DFLOOR=12'], None,
     'STOP level 123 [374999761581420,375000000000000] [17576390693064,17576451773909] '
     '[2775764465331,2775979042052] [135466535556050,135466897933608] [76562207937240,76562500000000] '
     '[83319950103759,83320319652556]',
     (627195, 123, 4199, 874, 304419, 4084)),
    ('control-five-floor-100', 'charge.cpp',
     BASE + ['-DLOW_MAX=1501', '-DHIGH_MIN=0', '-DFLOOR=-100', '-DFIVE_ONLY'], None,
     'STOP level 123 [936767458915710,936767578125000] [4480912022827,4480953527449] '
     '[52367985248565,52368164062500] [0,345501345] [0,183229758] [-120338869094850,-120338535308839]',
     (60726, 123, 357, 0, 28903, 1065)),
    ('control-six-floor-190', 'charge.cpp', BASE + ['-DLOW_MAX=1501', '-DHIGH_MIN=0', '-DFLOOR=-190'], None,
     'STOP level 123 [968749761581420,968750000000000] [1186535197759,1186586629586] '
     '[2776622772215,2776980400083] [0,345501345] [0,366459516] [-60156583786011,-60156250000000]',
     (28231, 123, 89, 0, 13422, 565)),
    ('control-three-bounds-floor600', 'charge.cpp',
     BASE + ['-DLOW_MAX=750', '-DHIGH_MIN=1501', '-DFLOOR=600', '-DTILT', '-DFOUR_SHORT'], None,
     'STOP level 123 [827391862869262,827392101287841] [49202603101729,49202644824981] '
     '[164891481399536,164891946315765] [87499955296514,87500345706938] [77391341328620,77391791343688] '
     '[-87500376999380,-87499979138376]',
     (15827, 123, 108, 6034, 1747, 0)),
]

STOP = re.compile(r'STOP level \d+( \[-?\d+,-?\d+\]){6}')
FINAL = re.compile(r'(BODY|INCOMPLETE) nodes (\d+) depth (\d+) sec [0-9.]+ leaves (\d+) (\d+) (\d+)')


def child_cpu():
    usage = getrusage(RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def no_core():
    # One control fails an assertion on purpose. It should not leave a core dump.
    _, hard = getrlimit(RLIMIT_CORE)
    if hard != 0:
        setrlimit(RLIMIT_CORE, (1, hard))


def execute(label, args, display, stdin=Path(os.devnull), cwd=HERE, binary=None):
    print('Running', label + ':', display, flush=True)
    start, before = time.perf_counter(), child_cpu()
    with open(stdin) as source:
        p = subprocess.run(args, executable=binary, cwd=cwd, stdin=source, capture_output=True,
                           text=True, env=ENV, preexec_fn=no_core)
    cpu, elapsed = child_cpu() - before, time.perf_counter() - start
    print(p.stdout, end='')
    for line in p.stderr.splitlines():
        print('stderr:', line)
    print(f'{cpu:.2f} s CPU, {elapsed:.2f} s elapsed', flush=True)
    return p


def fail(label, p, why):
    raise SystemExit(f'Unexpected result for {label}: {why} (status {p.returncode}, '
                     f'last lines {p.stdout.splitlines()[-3:]}, stderr {p.stderr.splitlines()[-3:]})')


def build(label, source, flags, work):
    binary = Path(work) / label
    p = execute('build', CXX + flags + [source, '-o', str(binary)],
                ' '.join(CXX + flags + [source, '-o', label]))
    if p.returncode != 0:
        fail('build ' + label, p, 'compilation failed')
    return str(binary)


def final_counts(lines):
    if len(lines) < 2 or not lines[-1].startswith('direct '):
        return None
    m = FINAL.fullmatch(lines[-2])
    if not m:
        return None
    return m.group(1), tuple(int(x) for x in m.groups()[1:]) + (int(lines[-1].split()[1]),)


def tree(label, source, flags, first, counts, work):
    binary = build(label, source, flags, work)
    p = execute(label, [label], f'./{label} < table.dat', stdin=HERE / 'table.dat', binary=binary)
    lines = p.stdout.splitlines()
    if p.returncode != 0 or p.stderr or not lines or lines[0] != first:
        fail(label, p, 'run failed')
    if final_counts(lines) != ('BODY', counts) or any(l.startswith('STOP') for l in lines):
        fail(label, p, f'expected BODY with counts {counts}')
    print('Expected counts confirmed for', label, flush=True)


def edited_table(work, name, knot, column, change):
    rows = [line.split() for line in (HERE / 'table.dat').read_text().splitlines()]
    hits = [r for r in rows if r[0] == str(knot)]
    assert len(hits) == 1
    hits[0][column] = str(int(hits[0][column]) + change)
    path = Path(work) / name
    path.write_text(''.join(' '.join(r) + '\n' for r in rows))
    return path


def describe(edit):
    knot, column, change = edit
    names = ['knot', 'g3', 'g4', "g4'", "g4''", 'g5', "g5'", 'g6', 'g7']
    return f'{names[column]} at T = {knot / 10000:g} changed by {change:+d} units of 10^-6'


def control_tree(label, source, flags, edit, stop, counts, work):
    binary = build(label, source, flags, work)
    if edit is None:
        table, shown = HERE / 'table.dat', 'table.dat'
    else:
        table, shown = edited_table(work, label + '.dat', *edit), 'a copy of table.dat with ' + describe(edit)
    p = execute(label, [label], f'./{label} < {shown}', stdin=table, binary=binary)
    lines = p.stdout.splitlines()
    stops = [l for l in lines if l.startswith('STOP')]
    if (p.returncode != 1 or p.stderr or stops != [stop] or not STOP.fullmatch(stop)
            or final_counts(lines) != ('INCOMPLETE', counts) or counts[0] > 8000000):
        fail(label, p, 'expected a STOP at the recorded box')
    print('Expected failure confirmed for', label, flush=True)


WRAPPER = '''
import runpy, sys, traceback
sys.argv = {argv!r}
try:
    runpy.run_path({script!r}, run_name='__main__')
except AssertionError as error:
    print('FAIL assertion:', traceback.extract_tb(error.__traceback__)[-1].line)
    raise SystemExit(1)
'''

EXAMPLE_763 = '''
import runpy, traceback
from flint import arb
check = runpy.run_path('example.py')['check']
try:
    check(arb('.763'), arb('.00772'))
except AssertionError as error:
    print('FAIL assertion:', traceback.extract_tb(error.__traceback__)[-1].line)
    raise SystemExit(1)
'''


def control_python(label, code, display, cwd, failing, check=None):
    p = execute(label, PY + ['-c', code], display, cwd=cwd)
    lines = p.stdout.splitlines()
    if p.returncode != 1 or p.stderr or lines[-1:] != ['FAIL assertion: ' + failing]:
        fail(label, p, 'expected the assertion ' + failing)
    if check is not None and not check(lines):
        fail(label, p, 'unexpected output before the failure')
    print('Expected failure confirmed for', label, flush=True)


def positive_score(lines):
    # The line printed for tau = .763 must show a score ball that lies above zero.
    if len(lines) < 2 or not lines[-2].startswith('s [0.763'):
        return False
    m = re.search(r'score \[(-?[0-9.e+-]+) \+/- ([0-9.e+-]+)\]', lines[-2])
    return m is not None and float(m.group(1)) - float(m.group(2)) > 0


def main():
    print(datetime.now(timezone.utc).strftime('%a %d %b %Y %H:%M:%S UTC'))
    gxx = subprocess.run(['g++', '--version'], capture_output=True, text=True).stdout.splitlines()[0]
    print('Python', sys.version.split()[0] + ',', gxx)
    try:
        import flint
    except ImportError:
        raise SystemExit('python-flint is required')
    print('python-flint', flint.__version__)
    for name in INPUTS:
        print('sha256', sha256((HERE / name).read_bytes()).hexdigest(), name)
    sys.stdout.flush()

    for script, args, last in PYTHON:
        p = execute(script, PY + [script] + args, ' '.join(['python3', script] + args))
        lines = p.stdout.splitlines()
        if p.returncode != 0 or p.stderr or not lines or not lines[-1].startswith(last):
            fail(script, p, 'expected status 0 and a last line starting with ' + repr(last))
        if script == 'phase.py' and [l for l in lines if l.startswith(' C J E')] != PHASE_LINES:
            fail(script, p, 'unexpected counts')
        print('Expected output confirmed for', script, flush=True)

    controls = 0
    with tempfile.TemporaryDirectory(dir=HERE) as work:
        for spec in TREES:
            tree(*spec, work)

        control_python('control-example-763', EXAMPLE_763,
                       'example.py, the same construction at tau = .763 and delta = .00772',
                       HERE, 'assert Y+charge<0', positive_score)
        controls += 1

        for label, failing, before in [
                ('control-phase-missing-cell', 'assert sum(mass)==6*P**3', PHASE_LINES[:1]),
                ('control-phase-nonempty-sphere', 'assert s>r or (s==r and p in h)', [])]:
            folder = Path(work) / label
            (folder / 'phases').mkdir(parents=True)
            for f in ('BCC.dat', 'A15.dat', 'C15.dat'):
                lines = (HERE / 'phases' / f).read_text().splitlines()
                if label.endswith('missing-cell') and f == 'A15.dat':
                    lines = lines[:-1]
                if label.endswith('nonempty-sphere') and f == 'BCC.dat':
                    lines[0] = '0 0 0 8 0 0 0 8 0 0 0 8'
                (folder / 'phases' / f).write_text(''.join(l + '\n' for l in lines))
            shown = ('phase.py with the last cell of A15.dat removed' if label.endswith('missing-cell') else
                     'phase.py with the first cell of BCC.dat replaced by (0,0,0), (8,0,0), (0,8,0), (0,0,8)')
            code = WRAPPER.format(argv=['phase.py'], script=str(HERE / 'phase.py'))
            control_python(label, code, shown, folder, failing,
                           lambda out, before=before: [l for l in out if l.startswith(' C J E')] == before)
            controls += 1

        edit = (12000, 3, 1)
        bad = edited_table(work, 'control-table-near.dat', *edit)
        code = WRAPPER.format(argv=['near.py', str(bad)], script=str(HERE / 'near.py'))
        control_python('control-table-near', code, 'python3 near.py on a copy of table.dat with ' + describe(edit),
                       HERE, 'assert sum(rows[26][2:5])==304853')
        controls += 1

        edit = (12000, 8, -1)
        bad = edited_table(work, 'control-table-seven.dat', *edit)
        binary = build('control-table-seven', 'prove.cpp', BASE, work)
        p = execute('control-table-seven', ['control-table-seven'],
                    './control-table-seven < a copy of table.dat with ' + describe(edit),
                    stdin=bad, binary=binary)
        if (p.returncode != -6 or p.stdout or
                "Assertion `6*table[k][7].a>=7*table[k][6].b' failed." not in p.stderr):
            fail('control-table-seven', p, 'expected the table assertion on 6 g7 >= 7 g6')
        print('Expected failure confirmed for control-table-seven', flush=True)
        controls += 1

        for spec in CONTROL_TREES:
            control_tree(*spec, work)
            controls += 1

    print(f'Verification of {len(PYTHON)} Python checks and {len(TREES)} trees, and {controls} controls PASS')


if __name__ == '__main__':
    main()
