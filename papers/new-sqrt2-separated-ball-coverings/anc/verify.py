#!/usr/bin/env python3
"""Check and replay the computer certificates of the ancillary folder.

  python3 verify.py --level 1     checksums and log accounting (seconds)
  python3 verify.py --level 2     level 1, then a quick replay (minutes)
  python3 verify.py --level 3     level 1, then the full replay (hours)

Replays run in a working copy of this folder (option --work, default a new temporary
directory), so the folder itself is never written to. New logs are kept in WORK/new/.
Each replayed log is compared with the recorded log after replacing the number that
follows each 'time' or 'sec' field (in the logs of stage4: each 'CPU' or 'sec' field)
by '*'. Nothing else is ignored.
"""
import argparse, datetime, hashlib, importlib.util, os, re, resource, shutil, subprocess, sys, tempfile, threading, time, traceback
from pathlib import Path
if not __debug__:
    raise RuntimeError('Run with Python assertions enabled')
sys.dont_write_bytecode = True
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
HERE = Path(__file__).resolve().parent

OPP2 = 'a4da085fbf4aeb02d164c54a301bb2f1bafc5631415f92a3a8826484574130e7'
SAFE6 = '9c7cfab8fd143ffb88e0a954c0764111f92b51d0c8065492ec1dfb1064a82ee0'
MIB = 1 << 20
CAP_FAN = 3840 * MIB      # stage3/replay.py and the recorded runs of stage3 rows
CAP_FIVE = 2048 * MIB     # stage2/replay.py and the recorded five-fan runs
CAP_OTHER = 2048 * MIB    # the shell scripts and the base runs
CAP_STAGE4 = 5800000 * 1024     # stage4: ulimit -v 5800000 of the recorded runs and of its scripts
CAP_SEARCH0 = 2999999 * 1024    # stage4: the recorded runs of search0.cpp (ulimit -v 2999999)
CONTROL_CPU = 120         # CPU seconds allowed to the control with a spoiled table
TIMING = re.compile(r' (time|sec) [0-9]+\.[0-9]+')
TIMING4 = re.compile(r' (CPU|sec) [0-9]+\.[0-9]+')
def utc(): return datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')
def sha(b): return hashlib.sha256(b).hexdigest()
def norm(s, timing=TIMING): return timing.sub(r' \1 *', s)

# ---------------------------------------------------------------- level 1

class Report:
    def __init__(self): self.fail = []
    def check(self, name, fn):
        try:
            msg = fn()
            print('ok  ', name + ('' if msg is None else ': ' + str(msg)), flush=True)
        except AssertionError as e:
            self.fail.append(name)
            where = traceback.extract_tb(e.__traceback__)[-1]
            print('FAIL', name + ': ' + (repr(e.args)[:2000] if e.args else 'assertion failed at %s line %d' % (Path(where.filename).name, where.lineno)), flush=True)
        except Exception as e:
            self.fail.append(name)
            print('FAIL', name + ': ' + type(e).__name__ + ': ' + str(e), flush=True)

def gaps(rows, start, end):
    """Uncovered parts of [start,end] for closed integer intervals (u,v), sorted by u."""
    high, out = start, []
    for u, v in sorted(rows):
        assert start <= u < v <= end, (u, v)
        if high < u: out.append((high, u))
        high = max(high, v)
    if high < end: out.append((high, end))
    return out

class Five:
    """A row of the five-fan sweep: stage2/repair/manifest and coverage/five.txt."""
    def __init__(self, code, u, v, n, h, layers, cells, bits, sec, visits, log):
        self.code, self.u, self.v, self.n, self.h = code, u, v, n, h
        self.layers, self.cells, self.bits, self.sec, self.visits, self.log = layers, cells, bits, sec, visits, log
    def verify(self, text, old=True):
        # The same accounting as Run.verify in stage3/replay.py, for the five-fan log format.
        z = text.splitlines()
        assert z[0] == f'axis {self.u} {self.v} millionths n {self.n} h {self.h} goal 209', z[0]
        assert z[1] == {'balanced': 'balanced', 'focus': 'axis refinement'}[self.code], z[1]
        assert z[-2].startswith(('  cells 0 links 0 ', 'computed 0 links 0 '))
        m = re.fullmatch(r'PASS axis (\d+) (\d+) visits (\d+) wedges (\d+) links (\d+) sec (\d+\.\d+)', z[-1])
        assert m and tuple(map(int, m.groups()[:-1])) == (self.u, self.v, self.visits, self.cells, self.bits), z[-1]
        if old: assert float(m[6]) == self.sec
        costs = [tuple(map(int, c)) for c in re.findall(r'^computed (\d+) links (\d+) ', text, re.M)]
        assert len(costs) == self.layers == sum(x.startswith('N ') for x in z)
        assert tuple(map(sum, zip(*costs))) == (self.cells, self.bits)
        assert sum(x.startswith(('  cells 0 links 0 ', 'computed 0 links 0 ')) for x in z) == 1 + sum(x.startswith('axis split ') for x in z)
        assert sum(x.startswith('PASS ') for x in z) == 1
        return z[-1]

def read_table(path):
    rows = []
    for line in Path(path).read_text().splitlines():
        if line.startswith('#') or not line.strip(): continue
        rows.append(line.split())
    return rows

def five_rows(root):
    manifest = [l.split() for l in (root / 'stage2/repair/manifest').read_text().splitlines()]
    table = read_table(root / 'coverage/five.txt')
    assert len(manifest) == len(table) == 33
    rows = []
    for (code, u, v, n, h), t in zip(manifest, table):
        tu, tv, tcode, tn, th, layers, cells, bits, sec, visits, log = t
        assert (tu, tv, tcode, tn, th) == (u, v, code, n, h), (t, code, u, v)
        assert log == f'stage2/repair/free/{u}-{v}.log'
        rows.append(Five(code, int(u), int(v), int(n), int(h), int(layers), int(cells), int(bits), float(sec), int(visits), log))
    return rows

def leaves_line(text, label, nodes, depth, leaves):
    s = text.rstrip().splitlines()[-1].split()
    assert s[0] == label and s[1] == 'nodes' and s[3] == 'depth' and s[5] == 'sec' and s[7] == 'leaves', s
    assert (int(s[2]), int(s[4]), tuple(map(int, s[8:]))) == (nodes, depth, leaves), s
    assert 2 * sum(leaves) == 1 + nodes
    return ' '.join(s)

# ---------------------------------------------------------------- the periodic example (folder example)

EXAMPLES = ['ex8_f5_d2', 'ex8_f6']
FLOATDIAG = re.compile(r'^(\[float diag\] .*= )\S+$', re.M)

def run_checkers(edir, names=EXAMPLES):
    """Run the three checkers in folder edir. Returns {checker: (exit statuses, stdout, last stderr line)}."""
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    def run(args):
        r = subprocess.run([sys.executable, '-B'] + args, cwd=edir, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           text=True, env=env, timeout=900)
        return r.returncode, r.stdout, (r.stderr.strip().splitlines() or [''])[-1]
    out = {}
    for c in ('check1.py', 'check3.py'):
        rs = [run([c, n]) for n in names]
        out[c] = ([r[0] for r in rs], ''.join(r[1] for r in rs), ' | '.join(r[2] for r in rs if r[2]))
    r = run(['check2.py', '.'] + names)
    out['check2.py'] = ([r[0]], r[1], r[2])
    return out

def example_level1(root, R):
    edir = root / 'example'
    def same():
        out = run_checkers(edir)
        for c in ('check1.py', 'check2.py', 'check3.py'):
            codes, text, err = out[c]
            assert codes == [0] * len(codes), (c, codes, err)
            rec = (edir / c.replace('.py', '.log')).read_text()
            if c == 'check2.py':
                text, rec = FLOATDIAG.sub(r'\1*', text), FLOATDIAG.sub(r'\1*', rec)
            assert text == rec, (c, 'output differs from the recorded log')
        l1 = (edir / 'check1.log').read_text()
        l2 = (edir / 'check2.log').read_text()
        l3 = (edir / 'check3.log').read_text()
        assert l1.count('PASS (a)-(e).') == 2 and 'ex8_f5_d2: 8 sites, 48 tetrahedra per period, DEN=100' in l1
        assert "FINAL: {'ex8_f5_d2': 'PPPP', 'ex8_f6': 'PPPP'}" in l2
        for x in ['min squared distance = 20184/10000', 'max squared circumradius = 247805874018531/249393580840000',
                  'row 20 (0-based; line 21 of ex8_f5_d2.tet)', 'degrees [5, 5, 5, 6, 5, 5] (5 of degree 5)',
                  "T = ['62787/80000', '13899/16000', '63639/80000', '6237/8000', '6267/8000', '31341/40000']",
                  'row 21 (0-based; line 22 of ex8_f6.tet)', 'degrees [5, 5, 5, 5, 5, 5] (6 of degree 5)']:
            assert x in l2, x
        assert l3.count('All checks passed.') == 2 and 'four-site orbits of diameter <= 2 48 match input' in l3
        return 'check1, check2, check3 reproduce their logs on ex8_f5_d2 and ex8_f6, all claims PASS'
    R.check('example: three exact checkers', same)
    def control():
        results = []
        for label, mutate in [('one coordinate changed (site 5, third coordinate +40)',
                               lambda z: z[:9] + [' '.join(z[9].split()[:2] + [str(int(z[9].split()[2]) + 40)])] + z[10:]),
                              ('DEN 101 in place of 100', lambda z: ['101'] + z[1:])]:
            with tempfile.TemporaryDirectory() as d:
                d = Path(d)
                for f in ('check1.py', 'check2.py', 'check3.py', 'ex8_f5_d2.tet'):
                    shutil.copyfile(edir / f, d / f)
                z = (edir / 'ex8_f5_d2.xyz').read_text().splitlines()
                assert z[0] == '100' and z[9] == '125 181 113'
                m = mutate(z)
                assert m != z and len(m) == len(z)
                (d / 'ex8_f5_d2.xyz').write_text('\n'.join(m) + '\n')
                out = run_checkers(d, ['ex8_f5_d2'])
                c1, c2, c3 = out['check1.py'], out['check2.py'], out['check3.py']
                final = [x for x in c2[1].splitlines() if x.startswith('FINAL:')]
                assert c1[0] != [0], ('check1 accepted the mutated copy', label)
                assert c3[0] != [0], ('check3 accepted the mutated copy', label)
                assert final and "'PPPP'" not in final[0], ('check2 accepted the mutated copy', label)
                results.append(f'{label}: check1 {c1[2][:60]!r}, check2 {final[0][7:]}, check3 {c3[2][:40]!r}')
        return 'all three checkers reject both mutated copies. ' + ' | '.join(results)
    R.check('example control: mutated copies are rejected', control)

# ---------------------------------------------------------------- the second implementation of the search (folder stage4)

S4_SHORT = {('4', '924000'), ('4', '915000'), ('6', '810000')}   # the rows of stage4 replayed at level 2
S4_VERSIONS = ['four'] + [f'six{j}' for j in range(1, 8)]
S4_TOTALS = (89, 310210203, 25998.75, 2142739, 36240263)        # rows, cells, CPU seconds, cells and options of the first grids

def load_audit(root):
    """stage4/audit.py of the folder root, loaded as a module."""
    spec = importlib.util.spec_from_file_location('stage4_audit_%x' % abs(hash(str(root))), root / 'stage4' / 'audit.py')
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def stage4_level1(root, R):
    audit = None
    def run_audit():
        nonlocal audit
        audit = load_audit(root)
        s = audit.audit(root / 'stage4', quiet=True)
        got = (s['rows'], s['cells'], s['seconds'], s['matched_cells'], s['matched_options'])
        assert got == S4_TOTALS, (got, S4_TOTALS)
        return (f"{s['rows']} logs agree with ledger.txt and roots.txt (digests, first and last lines, trees, counts); "
                f"{s['cells']:,} cells in {s['seconds']:,.2f} CPU s; first grids {s['matched_cells']:,} cells and "
                f"{s['matched_options']:,} options, as in the main programs")
    R.check('stage4: audit of the 89 logs against ledger.txt', run_audit)
    def against_main():
        rows = audit.read_ledger(root / 'stage4')
        cov = {}
        for name, k in (('four.txt', '4'), ('six.txt', '6')):
            for x in read_table(root / 'coverage' / name):
                u, v, code, n, h, q, layers, cells, bits, sec, c, log = x
                if c in ('yes', 'part'):
                    cov[(k, u, v)] = dict(code=code, n=n, h=h, q='0' if q == '-' else q, cells=cells, bits=bits, cited=c, log=log)
        assert len(cov) == 89, ('rows used by the proof in the coverage tables', len(cov))
        keys = [(r['degree'], r['a'], r['b']) for r in rows]
        assert sorted(keys) == sorted(cov), {'ledger only': sorted(set(keys) - set(cov)), 'coverage only': sorted(set(cov) - set(keys))}
        first = re.compile(r'^computed (\d+) links (\d+) ', re.M)
        for r in rows:
            c = cov[(r['degree'], r['a'], r['b'])]
            where = (r['degree'], r['a'], r['b'])
            assert (r['program'], r['N'], r['H0'], r['Q']) == (c['code'], c['n'], c['h'], c['q']), (where, 'program, N, H0 or Q')
            assert (r['main_cells'], r['main_options']) == (c['cells'], c['bits']), (where, 'main_cells or main_options')
            assert (c['cited'] == 'part') == (r['credited_b'] != r['b']), (where, 'credited_b')
            m = first.search((root / c['log']).read_text())
            assert m and (r['main_root_cells'], r['main_root_options']) == m.groups(), (where, 'main_root_cells or main_root_options', c['log'])
        return ('the 89 intervals are the rows used by the proof in coverage/four.txt (47) and coverage/six.txt (42), with the same '
                'program, N, H0 and Q; main_root_* equal the first computed line and main_* the PASS line of the logs of the main programs')
    if audit is not None:
        R.check('stage4: ledger.txt against the coverage tables and the logs of the main programs', against_main)
    def records():
        c = (root / 'stage4/control.log').read_text().splitlines()
        assert c[0] == 'adjustment=0 exit=0' and c[3].startswith('PASS axis 932000 936000 scored 41807 options 710719 '), c[:4]
        assert sum(x.startswith('interval ') for x in c[:4]) == 1, 'the run at the true prices did not pass at the root'
        assert c[4] == 'adjustment=2097152 exit=1' and 'unresolved at root (penalty control)' in c, c[4:]
        assert c[-2].startswith('FAIL axis 932000 936000 ') and c[-1] == 'OK penalty', c[-2:]
        out = []
        for v in S4_VERSIONS:
            z = (root / 'stage4/tests' / (v + '.log')).read_text().splitlines()
            ess = '28861 essential corners including 3802 half' if v == 'four' else '31003 essential corners including 4253 half'
            assert any(x.startswith('PASS 18697 caps,') and x.endswith(ess) for x in z), (v, 'PASS line')
            assert [x for x in z if x.startswith('poison=')] == ['poison=0 exit=0', 'poison=1 exit=4', 'poison=2 exit=5'], (v, 'poison lines')
            out.append(v)
        return ('control.log: PASS at the root at the true prices, FAIL at the root with the penalty; recorded unit tests of '
                + ', '.join(out) + ': 18697 comparisons, exits 0, 4, 5')
    R.check('stage4: recorded unit tests and penalty control', records)

# ---------------------------------------------------------------- the Lean formalisation (folder lean)

LEAN_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
LEAN_REPORTS = 172

def lean_declarations(folder, modules):
    """The theorems and lemmas declared in the modules, with their namespaces, and the text of Audit.lean generated from
    them, by the rules of lean/audit.py."""
    headers = ['import Counts', 'import Passes', '', '-- All named theorems, in build order.']
    names = []
    for module in modules:
        namespaces = []
        headers.append(f'\n-- {module}.lean')
        for line in (folder / f'{module}.lean').read_text(encoding='utf-8').splitlines():
            entry = re.match(r'^(namespace|end|theorem|lemma)\s+(\S+)', line)
            if entry is None:
                continue
            keyword, name = entry.groups()
            if keyword == 'namespace':
                namespaces.append(name)
            elif keyword == 'end':
                assert namespaces and namespaces.pop() == name, ('unbalanced namespace', module, name)
            else:
                full = '.'.join([*namespaces, name])
                names.append(full)
                headers.append('#print axioms ' + full)
        assert not namespaces, ('open namespace', module)
    return names, '\n'.join(headers) + '\n'

def lean_level1(root, R):
    def axioms():
        L = root / 'lean'
        audit_text = (L / 'Audit.lean').read_text(encoding='utf-8')
        modules = re.findall(r'^-- (\w+)\.lean$', audit_text, re.M)
        assert len(modules) == 26, ('modules named in Audit.lean', len(modules))
        sh = re.search(r'modules=\(([^)]*)\)', (L / 'check.sh').read_text())
        assert sh and sh[1].split() == modules, 'the module list of check.sh differs from Audit.lean'
        lake = re.search(r'roots = \[([^\]]*)\]', (L / 'lakefile.toml').read_text())
        assert lake and re.findall(r'"(\w+)"', lake[1]) == modules, 'the roots of lakefile.toml differ from Audit.lean'
        present = sorted(p.name for p in L.glob('*.lean'))
        assert present == sorted([m + '.lean' for m in modules] + ['Audit.lean']), ('Lean files', present)
        names, text = lean_declarations(L, modules)
        assert text == audit_text, 'Audit.lean is not the list generated from the declarations'
        seen = []
        for line in (L / 'AXIOMS.txt').read_text().splitlines():
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
            assert m, ('unexpected line in AXIOMS.txt', line)
            used = set(m[2].split(', ')) if m[2] else set()
            assert used <= LEAN_AXIOMS, ('axiom other than propext, Classical.choice, Quot.sound', line)
            seen.append(m[1])
        assert seen == names, ('AXIOMS.txt and the declared names differ', len(seen), len(names),
                               [(a, b) for a, b in zip(seen, names) if a != b][:3])
        assert len(names) == LEAN_REPORTS, len(names)
        bad = []
        for p in sorted(L.glob('*.lean')):
            for i, line in enumerate(p.read_text(encoding='utf-8').splitlines(), 1):
                if re.search(r'\b(sorry|admit|native_decide)\b', line) or re.match(r'\s*(axiom|unsafe|opaque)\b', line):
                    bad.append(f'{p.name}:{i}')
        assert not bad, ('sorry, admit, native_decide, axiom, unsafe or opaque in the sources', bad)
        log = (L / 'check.log').read_text().splitlines()
        assert log[-1] == f'Verified {LEAN_REPORTS} theorem reports. Only standard axioms occurred.', log[-1]
        return (f'{len(names)} reports in AXIOMS.txt, one for each theorem and lemma of the 26 modules in order, '
                f'only propext, Classical.choice, Quot.sound; Audit.lean, check.sh and lakefile.toml agree; '
                f'no sorry, admit, native_decide or axiom declaration; check.log ends with the verification line')
    R.check('lean: AXIOMS.txt against the declarations of the Lean modules (no Lean needed)', axioms)

def level1(root):
    """root is a copy of the ancillary folder (normally the folder of this script)."""
    R = Report()
    print('level 1 on', root.name, 'started', utc(), flush=True)

    def sums():
        listed = {}
        for line in (root / 'SHA256SUMS').read_text().splitlines():
            h, p = line.split('  ', 1)
            assert p not in listed, p
            listed[p] = h
        assert list(listed) == sorted(listed), 'SHA256SUMS is not sorted'
        present = sorted(str(p.relative_to(root)) for p in root.rglob('*') if p.is_file())
        present.remove('SHA256SUMS')
        missing = [p for p in listed if not (root / p).is_file()]
        extra = [p for p in present if p not in listed]
        bad = [p for p in listed if (root / p).is_file() and sha((root / p).read_bytes()) != listed[p]]
        assert not missing and not extra and not bad, {'missing': missing, 'not listed': extra, 'digest differs': bad}
        return f'{len(listed)} files'
    R.check('checksums (SHA256SUMS)', sums)

    def tables():
        opp = (root / 'stage2/repair/opp2.dat').read_bytes()
        safe = (root / 'stage1/equal/safe6.dat').read_bytes()
        assert sha(opp) == OPP2 and sha(safe) == SAFE6
        assert len(opp.split()) == len(safe.split()) == 42 * 15
        diff = [(i, a, b) for i, (a, b) in enumerate(zip(safe.split(), opp.split())) if a != b]
        assert diff == [(25 * 15 + 10, b'-2671318', b'-2911318')], diff
        return 'opp2.dat and safe6.dat differ only in entry 386 (row 26, column 11, counting from one)'
    R.check('coefficient tables', tables)

    # stage3/replay.py: manifests, logs, the band, scalar logs, final four coverage
    replay = None
    def load_replay():
        nonlocal replay
        cwd = os.getcwd()
        sys.path.insert(0, str(root / 'stage3'))
        try:
            import replay as rp
        finally:
            sys.path.pop(0)
        replay = rp
        os.environ['TMPDIR'] = cwd if os.access(cwd, os.W_OK) else tempfile.gettempdir()
        return 'imported; table assertions of replay.py passed'
    R.check('stage3/replay.py import', load_replay)
    rows46 = []
    def records():
        nonlocal rows46
        rows46 = replay.records()
        return f'{len(rows46)} rows of manifest4, manifest6, manifestG'
    if replay is not None:
        R.check('stage3/replay.py records (four, six, shelf, band, scalar logs)', records)

    def coverage46():
        m4 = [l.split() for l in (root / 'stage3/manifest4').read_text().splitlines()]
        mg = [l.split() for l in (root / 'stage3/manifestG').read_text().splitlines()]
        m6 = [l.split() for l in (root / 'stage3/manifest6').read_text().splitlines()]
        band = (912860, 912880)
        iv4 = [(int(r[1]), int(r[2])) for r in m4] + [band]
        g4 = gaps(iv4, 707106, 950000)
        final = [(int(r[1]), int(r[2])) for r in m4 if int(r[1]) < 922000] + [band] + [(int(r[1]), int(r[2])) for r in mg]
        gf = gaps(final, 707106, 950000)
        g6 = gaps([(int(r[1]), int(r[2])) for r in m6], 707106, 897000)
        gG = gaps([(int(r[1]), int(r[2])) for r in mg], 922000, 950000)
        assert not g4 and not gf and not g6 and not gG, {'four gaps': g4, 'final four gaps': gf, 'six gaps': g6, 'shelf gaps': gG}
        return f'four {len(m4)}+band rows cover [707106,950000]; final rule {len(final)} rows cover it; six {len(m6)} rows cover [707106,897000]'
    R.check('interval coverage at four and six', coverage46)

    fives = []
    def five():
        nonlocal fives
        fives = five_rows(root)
        for r in fives:
            r.verify((root / r.log).read_text())
        g = gaps([(r.u, r.v) for r in fives], 707000, 972000)
        assert not g, ('five gaps', g)
        return (f'33 rows cover [707000,972000]; cells {sum(r.cells for r in fives):,} transitions {sum(r.bits for r in fives):,} '
                f'CPU seconds {sum(r.sec for r in fives):,.2f}')
    R.check('five-fan rows', five)

    def cited(r, six):
        if six or r.code == 'shelf' or r.log.endswith('912860-912880.log'): return 'yes'
        return 'yes' if r.v <= 922000 else 'part' if r.u < 922000 else 'no'
    def tabfile(name, rows):
        t = read_table(root / 'coverage' / name)
        assert len(t) == len(rows), (name, len(t), len(rows))
        for x, r in zip(t, rows):
            u, v, code, n, h, q, layers, cells, bits, sec, c, log = x
            assert (int(u), int(v), int(n), int(h), q, int(layers), int(cells), int(bits), float(sec)) == \
                   (r.u, r.v, r.n, r.h, r.q, r.layers, r.cells, r.bits, r.sec), (name, x)
            assert code == ('band' if r.code.endswith('/even') else r.code), (code, r.code)
            assert log == r.where, (log, r.where)
            assert c == cited(r, name == 'six.txt'), (name, x)
        return t
    def tables46():
        out = []
        for name, man, base in [('four.txt', ['manifest4', 'manifestG'], True), ('six.txt', ['manifest6'], False)]:
            rows = []
            for m in man:
                for l in (root / 'stage3' / m).read_text().splitlines():
                    rows.append(replay.Run.parse(l))
            if base: rows.append(replay.band)
            rows.sort(key=lambda r: (r.u, r.code == 'shelf'))
            class W:  # adds the path relative to this folder
                def __init__(s, r): s.__dict__.update(r.__dict__); s.where = os.path.normpath('stage3/' + r.log)
            t = tabfile(name, [W(r) for r in rows])
            out.append(f'{name} {len(t)} rows')
        return ', '.join(out)
    if replay is not None:
        R.check('coverage tables four.txt and six.txt', tables46)

    def tables_txt():
        n = 0
        lines = (root / 'stage3/TABLES.txt').read_text().splitlines()
        assert lines[0].split() == ['log', 'sha256_log', 'coefficient_table', 'sha256_table']
        listed = {}
        for line in lines[1:]:
            f, h, t, ht = line.split()
            p = root / 'stage3' / f
            assert sha(p.read_bytes()) == h, f
            if t != '-': assert sha((root / 'stage3' / t).read_bytes()) == ht, t
            listed[os.path.normpath(f)] = t
            n += 1
        need = {}
        for m in ['manifest4', 'manifestG', 'manifest6']:
            for l in (root / 'stage3' / m).read_text().splitlines():
                need[os.path.normpath(l.split()[-1])] = '../stage2/repair/opp2.dat'
        for r in five_rows(root):
            need[os.path.normpath('../' + r.log)] = '../stage2/repair/opp2.dat'
        for f in ['../stage2/even/logs/912860-912880.log', '../stage2/upper/run.log', '../stage2/flat/run.log']:
            need[os.path.normpath(f)] = '../stage1/equal/safe6.dat'
        wrong = {f: (t, listed.get(f)) for f, t in need.items() if listed.get(f) != t}
        assert not wrong, wrong
        return f'{n} log digests and their coefficient tables'
    R.check('stage3/TABLES.txt', tables_txt)

    def base():
        a = leaves_line((root / 'stage1/four/body.log').read_text(), 'BODY', 966407, 97, (795, 722, 481687))
        b = leaves_line((root / 'stage1/four/seven.log').read_text(), 'BODY', 26189, 35, (10, 1445, 11640))
        near = (root / 'stage1/near4.log').read_text().splitlines()
        gaps_ = [float(x) for x in re.findall(r'\[([0-9.]+) \+/-', near[-1])]
        assert near[-1].startswith('row gaps ') and len(gaps_) == 5 and min(gaps_) > .0474, near[-1]
        dom = (root / 'stage1/domain.log').read_text().splitlines()
        assert dom[-1] == 'All decimal bounds in DOMAIN passed'
        return 'plain run: ' + a + '; seven run: ' + b
    R.check('reference inequality logs (body, seven, near4, domain)', base)

    def small():
        s = (root / 'stage2/checks/sharp.log').read_text().splitlines()
        for d, lo in [(5, 970382187237), (6, 917784952596), (7, 859078464138), (8, 830122612777)]:
            assert any(x.startswith(f'PASS {d} ') and f'root between {lo} and {lo+1}' in x for x in s), d
        assert s[-1] == 'PASS degree seven chord comparisons'
        e = (root / 'stage2/checks/even.log').read_text().splitlines()
        assert len(e) == 4 and e[0].startswith('gap [0.19000') and e[-1].startswith('adjacent contact excess upper bound')
        d = (root / 'stage2/checks/degree.log').read_text().splitlines()
        assert d[0].startswith('PASS case 2 nodes 25465 depth 48 ') and d[1].startswith('PASS case 3 nodes 910289 depth 76 ')
        assert d[2].startswith('PASS case 4 nodes 110193 depth 76 ') and d[-1] == 'PASS separated link vertices and empty spheres'
        return 'sharp.log, even.log, degree.log'
    R.check('small geometric checks', small)

    def upper_flat():
        u = (root / 'stage2/upper/run.log').read_text().splitlines()
        heads = [x for x in u if x.startswith('comparison slope')]
        assert heads == ['comparison slope -32/100 mode 1 allowances 0 0 millionths',
                         'comparison slope 14/100 mode 3 allowances 142000 45000 millionths',
                         'comparison slope 22/100 mode 4 allowances 113000 51000 millionths',
                         'comparison slope 189/100 mode 0 allowances 0 0 millionths'], heads
        rng = [x for x in u if x.startswith('degree ')]
        assert [x.split(' initial')[0] for x in rng] == ['degree 4 axis range 950000 to 1000000'] * 3 + ['degree 6 axis range 897000 to 918000']
        assert u.count('PASS comparison minus P') == 4 and u[-1] == 'PASS comparison minus P'
        f = (root / 'stage2/flat/run.log').read_text().splitlines()
        assert 'PASS two-distance comparison and degree-three trigger' in f and 'PASS slope bounds' in f
        assert f[-1] == 'PASS 2048 words with 1873 active throughout the middle, -sum P6 at least 600 millionths'
        return 'UPPER: 4 passes (degree 4 modes 1, 3, 4 on [950000,1000000], degree 6 on [897000,918000]); FLAT: 3 passes'
    R.check('UPPER and FLAT logs', upper_flat)

    def scalar_more():
        s = (root / 'stage3/tiny/sym.log').read_text()
        c = float(re.search(r'coefficient \[([0-9.]+) ', s)[1])
        assert c > .45, c
        sup = (root / 'stage3/r4/supports.package.log').read_text().splitlines()
        assert sup[-1] == 'PASS'
        st = (root / 'stage3/r4/start.log').read_text().splitlines()
        assert st[:6] == [f'{n} startup passed' for n in ['crisp', 'keen', 'pace', 'roomy', 'slice', 'pack']]
        return 'tiny/sym.log coefficient %.6f > .45; supports.package.log ends in PASS; start.log' % c
    R.check('scalar and table audit logs', scalar_more)

    def totals():
        m4 = [replay.Run.parse(l) for l in (root / 'stage3/manifest4').read_text().splitlines()]
        mg = [replay.Run.parse(l) for l in (root / 'stage3/manifestG').read_text().splitlines()]
        m6 = [replay.Run.parse(l) for l in (root / 'stage3/manifest6').read_text().splitlines()]
        final = [r for r in m4 if r.u < 922000] + [replay.band] + mg
        assert len(final) == 47 and sum(r.cells for r in final) == 111829093
        assert len(m6) == 42 and sum(r.cells for r in m6) == 296479834 and sum(r.bits for r in m6) == 649469737
        assert round(sum(r.sec for r in m6), 2) == 26363.20
        return (f'final four rule: 47 rows, {sum(r.cells for r in final):,} cells; six: 42 rows, '
                f'{sum(r.cells for r in m6):,} cells, {sum(r.bits for r in m6):,} transitions, {sum(r.sec for r in m6):,.2f} CPU s')
    if replay is not None:
        R.check('totals', totals)

    example_level1(root, R)
    stage4_level1(root, R)
    lean_level1(root, R)

    print('level 1', 'PASS' if not R.fail else 'FAIL (%d): %s' % (len(R.fail), '; '.join(R.fail)), utc(), flush=True)
    return replay, rows46, fives, not R.fail

# ---------------------------------------------------------------- replays

class Task:
    def __init__(self, tid, label, cost, run, recorded=None):
        # cost orders the work (longest first); recorded is the CPU time in the recorded log, where there is one
        self.tid, self.label, self.cost, self.run = tid, label, cost, run
        self.recorded = recorded
        self.result = None
        self.needs = {}    # programs to compile before the replay: name -> (command, folder, output)

def limits(cap, cpu=None):
    def f():
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        if cpu is not None:
            resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu + 10))
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        if hard == resource.RLIM_INFINITY or cap <= hard:
            resource.setrlimit(resource.RLIMIT_AS, (cap, hard))
    return f

def run_child(cmd, cwd, out, cap, stdin=None, merge=False, env=None, cpu=None):
    """Run cmd with output to the file out. Returns (returncode, cpu seconds, max RSS in MiB)."""
    with open(out, 'wb') as fo, (open(stdin, 'rb') if stdin else open(os.devnull, 'rb')) as fi, open(str(out) + '.stderr', 'wb') as fe:
        p = subprocess.Popen([str(c) for c in cmd], cwd=cwd, stdin=fi, stdout=fo, stderr=subprocess.STDOUT if merge else fe,
                             preexec_fn=limits(cap, cpu), env=env)
        _, status, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
    return p.returncode, ru.ru_utime + ru.ru_stime, ru.ru_maxrss / 1024

def drop_progress(text):
    """stage2/upper/check.cpp and stage2/flat/proof.cpp also print a 'visits' line whenever a CPU-time threshold has
    passed. Those lines depend on the speed of the machine. Keep only the final 'visits' line of each search, which
    is the one followed by the PASS line."""
    z = text.splitlines(True)
    return ''.join(x for i, x in enumerate(z) if not (x.startswith('visits ') and not (i + 1 < len(z) and z[i + 1].startswith('PASS'))))

def compare(new_text, old_text, timing=TIMING):
    a, b = norm(new_text, timing).splitlines(), norm(old_text, timing).splitlines()
    if a == b:
        return 'MATCH', ''
    diffs = []
    for i in range(max(len(a), len(b))):
        x = a[i] if i < len(a) else '<missing>'
        y = b[i] if i < len(b) else '<missing>'
        if x != y:
            xs, ys = x.split(), y.split()
            fields = [f'{j}:{p}->{q}' for j, (p, q) in enumerate(zip(ys, xs)) if p != q][:6]
            if len(xs) != len(ys): fields.append(f'fields {len(ys)}->{len(xs)}')
            diffs.append(f'line {i+1} ' + ' '.join(fields))
            if len(diffs) >= 3: break
    return 'MISMATCH', f'{len(a)} vs {len(b)} lines; ' + '; '.join(diffs)

def tasks_for(level, work, replay, rows46, fives):
    """All replay tasks for the given level, as Task objects with a run(ctx) function."""
    W = work
    py = sys.executable
    env = dict(os.environ, PATH=str(W / 'bin') + os.pathsep + os.environ.get('PATH', ''), TMPDIR=str(W / 'tmp'),
               PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', LC_ALL='C')
    new = W / 'new'
    T = []
    def out_path(rel):
        p = new / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        return p
    def script_task(tid, label, cost, cmd, cwd, recorded, select=None, cap=CAP_OTHER, outname=None, progress=False, sec=None):
        def run(ctx):
            o = out_path(outname or recorded)
            rc, cpu, rss = run_child(cmd, W / cwd, o, cap, env=env)
            text = o.read_text(errors='replace')
            if rc: return 'MISMATCH', f'exit status {rc}', cpu, rss, None
            old = (W / recorded).read_text()
            if select: old = select(old)
            if progress: text, old = drop_progress(text), drop_progress(old)
            st, why = compare(text, old)
            return st, why, cpu, rss, None
        T.append(Task(tid, label, cost, run, sec))
    # reference inequality, small checks, scalar bounds, UPPER, FLAT, table audit
    script_task('four-plain', 'stage1/four/run.sh', 75, ['sh', 'four/run.sh'], 'stage1', 'stage1/four/body.log', sec=74.53)
    script_task('four-seven', 'stage1/four/seven.sh', 3, ['sh', 'four/seven.sh'], 'stage1', 'stage1/four/seven.log', sec=2.29)
    script_task('near4', 'stage1/near4.py', 2, [py, 'near4.py'], 'stage1', 'stage1/near4.log')
    script_task('domain', 'stage1/domain.py', 1, [py, 'domain.py'], 'stage1', 'stage1/domain.log')
    script_task('sharp', 'stage2/checks/sharp.py', 1, [py, 'sharp.py'], 'stage2/checks', 'stage2/checks/sharp.log')
    script_task('even-gaps', 'stage2/checks/even.py', 1, [py, 'even.py'], 'stage2/checks', 'stage2/checks/even.log')
    def degree(ctx):
        o = out_path('stage2/checks/degree.log')
        c = W / 'stage2/checks'
        rc = subprocess.run(['g++', '-O2', '-Wall', '-Wextra', '-std=c++20', '-fsanitize=undefined', '-fno-sanitize-recover=all',
                             'degree.cpp', '-o', 'degree'], cwd=c, preexec_fn=limits(CAP_OTHER), env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT).returncode
        if rc: return 'MISMATCH', 'compilation failed', 0, 0, None
        rc1, cpu1, rss1 = run_child([c / 'degree'], c, o, CAP_OTHER, env=env)
        o2 = out_path('stage2/checks/degree.twelve.log')
        rc2, cpu2, rss2 = run_child([py, 'twelve.py'], c, o2, CAP_OTHER, env=env)
        if rc1 or rc2: return 'MISMATCH', f'exit status {rc1} {rc2}', cpu1 + cpu2, max(rss1, rss2), None
        o.write_text(o.read_text() + o2.read_text())
        st, why = compare(o.read_text(), (W / 'stage2/checks/degree.log').read_text())
        return st, why, cpu1 + cpu2, max(rss1, rss2), None
    T.append(Task('degree', 'stage2/checks/degree.cpp + twelve.py', 4, degree))
    script_task('upper', 'stage2/upper/run.sh', 46, ['sh', 'upper/run.sh'], 'stage2', 'stage2/upper/run.log', progress=True, sec=45.33)
    script_task('flat', 'stage2/flat/run.sh', 40, ['sh', 'flat/run.sh'], 'stage2', 'stage2/flat/run.log', progress=True)
    script_task('sym', 'stage3/tiny/sym.py', 1, [py, 'tiny/sym.py'], 'stage3', 'stage3/tiny/sym.log')
    script_task('supports', 'stage3/r4/supports.py', 2, [py, 'r4/supports.py'], 'stage3', 'stage3/r4/supports.package.log')
    script_task('start', 'stage3/r4/start.sh', 30, ['sh', 'r4/start.sh'], 'stage3', 'stage3/r4/start.log',
                select=lambda s: ''.join(s.splitlines(True)[:6]))
    # a control that must not pass: the shortest five-fan row with a spoiled table
    def control(ctx):
        rows = [l.split() for l in (W / 'stage2/repair/opp2.dat').read_text().splitlines()]
        assert len(rows) == 42 and all(len(r) == 15 for r in rows)
        for i in range(14, 28):          # the second block, R_6: lower each constant coefficient by 10^8 units, that is by 1
            rows[i][0] = str(int(rows[i][0]) - 10**8)
        spoiled = W / 'tmp' / 'spoiled.dat'
        spoiled.write_text(''.join(' '.join(r) + '\n' for r in rows))
        o = out_path('controls/five-962000-972000-spoiled.log')
        rc, cpu, rss = run_child([ctx['bin'] / 'five-balanced', 962000, 972000, 64, 9], W / 'stage2', o, CAP_FIVE,
                                 stdin=spoiled, env=env, cpu=CONTROL_CPU)
        z = o.read_text(errors='replace').splitlines()
        if any(x.startswith('PASS') for x in z):
            return 'MISMATCH', 'the control printed a PASS line', cpu, rss, None
        walks = sum(x.startswith('  best ') for x in z)
        if not walks:
            return 'MISMATCH', 'the control reported no bad walk', cpu, rss, None
        return 'EXPECTED', f'no PASS line; {walks} passes reported bad walks; exit status {rc}', cpu, rss, None
    T.append(Task('control-spoiled', 'control: spoiled table, balanced [962000,972000]', 60, control))
    # optional controls (not used by the proof)
    script_task('labels-cand3', 'stage3/cuts/labels.py', 1, [py, 'cuts/labels.py'], 'stage3', 'stage3/cuts/labels.log')
    script_task('labels-cand4', 'stage3/cuts/labels.py --four', 1, [py, 'cuts/labels.py', '--four'], 'stage3', 'stage3/cuts/labels4.log')
    script_task('points', 'stage3/r4/points/verify.py', 2, [py, 'r4/points/verify.py'], 'stage3', 'stage3/r4/points/verify.log')
    script_task('words', 'stage3/r4/points/words.py', 1, [py, 'r4/points/words.py'], 'stage3', 'stage3/r4/points/words.log')
    for path, expected, log, args in replay.scalar:
        def run(ctx, path=path, expected=expected, log=log, args=args):
            prog = ctx['bin'] / ('scalar-' + Path(log).stem + '-' + path.stem)
            o = out_path('stage3/' + log)
            rc, cpu, rss = run_child([prog, *args], W / 'stage3', o, CAP_FAN, env=env)
            if rc: return 'MISMATCH', f'exit status {rc}', cpu, rss, None
            text = o.read_text()
            replay.verify_scalar(text, expected)
            st, why = compare(text, (W / 'stage3' / log).read_text())
            return st, why, cpu, rss, None
        sec = float((HERE / 'stage3' / log).read_text().split()[6])
        T.append(Task('scalar-' + log, 'stage3/' + str(path), sec, run, sec))
    # fan rows
    selected46 = list(rows46) + [replay.band]
    selectedF = list(fives)
    if level == 2:
        selected46 = [r for r in selected46 if (r.code, r.u) in {('shelf', 932000), ('join', 890000)}]
        selectedF = [r for r in selectedF if r.u == 944000]
        assert len(selected46) == 2 and len(selectedF) == 1
    for r in selected46:
        def run(ctx, r=r):
            band = r is replay.band
            prog = ctx['bin'] / ('band' if band else r.code + ('-show' if r.source.name == 'show.cpp' else ''))
            rel = os.path.normpath('stage3/' + r.log)
            o = out_path(rel)
            cmd = [prog, r.u, r.v, r.n, r.h] + ([r.q] if r.q != '-' else [])
            table = W / ('stage1/equal/safe6.dat' if band else 'stage2/repair/opp2.dat')
            rc, cpu, rss = run_child(cmd, W / 'stage3', o, CAP_FAN, stdin=table, merge=r.code in replay.fixed, env=env)
            if rc: return 'MISMATCH', f'exit status {rc}', cpu, rss, None
            text = o.read_text()
            try:
                last = r.verify(text, False)
            except AssertionError as e:
                return 'MISMATCH', 'accounting: ' + repr(e.args), cpu, rss, None
            old = (W / rel).read_text()
            if r.code in replay.fixed:
                assert old.endswith('exit=0\n')
                old = old[:-len('exit=0\n')]
            st, why = compare(text, old)
            return st, why, cpu, rss, float(last.split()[-1])
        T.append(Task(('band' if r is replay.band else r.code) + f'-{r.u}-{r.v}', f'{r.k}-fan {r.code if r is not replay.band else "band"} [{r.u},{r.v}]', r.sec, run, r.sec))
    for r in selectedF:
        def run(ctx, r=r):
            prog = ctx['bin'] / ('five-' + r.code)
            o = out_path(r.log)
            rc, cpu, rss = run_child([prog, r.u, r.v, r.n, r.h], W / 'stage2', o, CAP_FIVE, stdin=W / 'stage2/repair/opp2.dat', env=env)
            if rc: return 'MISMATCH', f'exit status {rc}', cpu, rss, None
            text = o.read_text()
            try:
                last = r.verify(text, False)
            except AssertionError as e:
                return 'MISMATCH', 'accounting: ' + repr(e.args), cpu, rss, None
            st, why = compare(text, (W / r.log).read_text())
            return st, why, cpu, rss, float(last.split()[-1])
        T.append(Task(f'five-{r.u}-{r.v}', f'5-fan {r.code} [{r.u},{r.v}]', r.sec, run, r.sec))
    T += stage4_tasks(level, W, out_path, env)
    return T, env

def stage4_tasks(level, W, out_path, env):
    """The replays of stage4: compilation of the nine sources, the unit tests with their deliberate corruptions, the
    penalty control, the recount of the first grids of search0.cpp, and rows of ledger.txt (three at level 2, all 89 at
    level 3)."""
    audit = load_audit(W)
    rows = audit.read_ledger(W / 'stage4')
    env4 = {k: v for k, v in env.items() if k != 'FAN_SAVE'}   # FAN_SAVE would make six3.cpp to six7.cpp save their frontiers
    S = W / 'stage4'
    T = []
    def program(r):
        stem = r['source'][:-len('.cpp')]
        name = f"s4-{r['program']}-{stem}"
        return name, (['sh', 'build.sh', r['program'], r['source'], str(W / 'progs' / name)], S, W / 'progs' / name)
    # compilation: each source against the program of its shortest row
    shortest = {}
    for r in rows:
        if r['source'] not in shortest or float(r['cpu_seconds']) < float(shortest[r['source']]['cpu_seconds']):
            shortest[r['source']] = r
    assert len(shortest) == 9
    def compiled(ctx):
        names = sorted(p.name[len('build-'):-len('.log')] for p in (W / 'tmp').glob('build-s4-*.log'))
        noisy = [n for n in names if (W / 'tmp' / f'build-{n}.log').stat().st_size]
        missing = [n for n in names if not os.access(ctx['bin'] / n, os.X_OK)]
        if missing: return 'MISMATCH', 'not built: ' + ' '.join(missing), 0.0, 0.0, None
        return 'MATCH', f'{len(names)} programs, ' + ('no compiler output' if not noisy else 'compiler output for ' + ' '.join(noisy)), 0.0, 0.0, None
    t = Task('s4-compile', 'stage4 compilation of the nine sources (build.sh)', 1, compiled)
    t.needs = dict(program(r) for r in shortest.values())
    T.append(t)
    # unit tests and their two deliberate corruptions
    keep = lambda s: [x for x in s.splitlines() if x.startswith(('PASS', 'REJECT', 'poison='))]
    for v in S4_VERSIONS:
        def run(ctx, v=v):
            d = W / 'tmp' / f's4-test-{v}'
            d.mkdir(parents=True, exist_ok=True)
            o = out_path(f'stage4/tests/{v}.log')
            rc, cpu, rss = run_child(['sh', 'test.sh', v, d], S, o, CAP_STAGE4, merge=True, env=env4)
            text = o.read_text(errors='replace')
            if rc or not text.rstrip().endswith('OK ' + v): return 'MISMATCH', f'exit status {rc}', cpu, rss, None
            if keep(text) != keep((S / 'tests' / f'{v}.log').read_text()):
                return 'MISMATCH', 'the PASS, REJECT or poison lines differ from the recorded log', cpu, rss, None
            return 'MATCH', 'poison 0 passes, poison 1 exit 4, poison 2 exit 5, counts as recorded', cpu, rss, None
        T.append(Task(f's4-test-{v}', f'stage4/test.sh {v}', 12, run))
    # the penalty control: four.cpp on [932000,936000] at the true prices and with a penalty per marked transition
    def penalty(ctx):
        d = W / 'tmp' / 's4-penalty'
        d.mkdir(parents=True, exist_ok=True)
        o = out_path('stage4/control.log')
        rc, cpu, rss = run_child(['sh', 'penalty.sh', d], S, o, CAP_STAGE4, merge=True, env=env4)
        if rc: return 'MISMATCH', f'exit status {rc}', cpu, rss, None
        st, why = compare(o.read_text(), (S / 'control.log').read_text(), TIMING4)
        if st != 'MATCH': return st, why, cpu, rss, None
        return 'EXPECTED', 'true prices: PASS at the root; penalty 2097152: FAIL at the root, exit status 1; output as recorded', cpu, rss, None
    T.append(Task('s4-penalty', 'stage4 control: penalty.sh on [932000,936000]', 160, penalty))
    # the recount of the first grids of the 39 rows of search0.cpp
    def roots(ctx):
        d = W / 'tmp' / 's4-roots'
        d.mkdir(parents=True, exist_ok=True)
        o = out_path('stage4/roots.txt')
        rc, cpu, rss = run_child(['sh', 'roots.sh', d], S, o, CAP_STAGE4, env=env4)
        if rc: return 'MISMATCH', f'exit status {rc}', cpu, rss, None
        if o.read_text() != (S / 'roots.txt').read_text(): return 'MISMATCH', 'output differs from roots.txt', cpu, rss, None
        return 'MATCH', '39 lines equal to roots.txt', cpu, rss, None
    T.append(Task('s4-roots', 'stage4/roots.sh', 45, roots))
    # rows
    sel = rows if level == 3 else [r for r in rows if (r['degree'], r['a']) in S4_SHORT]
    assert level == 3 or len(sel) == len(S4_SHORT)
    for r in sel:
        def run(ctx, r=r):
            name, _ = program(r)
            o = out_path('stage4/' + r['log'])
            table = W / ('stage1/equal/safe6.dat' if r['program'] == 'band' else 'stage2/repair/opp2.dat')
            cap = CAP_SEARCH0 if r['source'] == 'search0.cpp' else CAP_STAGE4
            rc, cpu, rss = run_child([ctx['bin'] / name, r['a'], r['b'], r['N'], r['H0'], r['Q'], 0], S, o, cap,
                                     stdin=table, merge=True, env=env4)
            if rc: return 'MISMATCH', f'exit status {rc}', cpu, rss, None
            text = o.read_text()
            try:
                got = audit.check_log(text.splitlines(), r)
                assert got[:5] == tuple(int(r[k]) for k in ('root_cells', 'root_options', 'cells', 'options', 'nodes')), got
            except AssertionError as e:
                return 'MISMATCH', 'accounting: ' + repr(e.args)[:300], cpu, rss, None
            st, why = compare(text, (S / r['log']).read_text(), TIMING4)
            return st, why, cpu, rss, float(got[5])
        t = Task(f"s4-row-{r['degree']}-{r['a']}", f"stage4 {r['degree']}-row {r['source']} {r['program']} [{r['a']},{r['b']}]",
                 float(r['cpu_seconds']), run, float(r['cpu_seconds']))
        t.needs = dict([program(r)])
        T.append(t)
    return T

def builds(work, replay, tasks, env, jobs):
    """Compile every program needed by the tasks, at most `jobs` compilations at a time."""
    W = work
    (W / 'bin').mkdir(exist_ok=True)
    wrapper = W / 'bin' / 'python3'   # the scripts call python3: make it this interpreter (a symbolic link would lose a virtual environment)
    wrapper.write_text('#!/bin/sh\nexec "%s" "$@"\n' % sys.executable)
    wrapper.chmod(0o755)
    b = W / 'progs'
    b.mkdir(exist_ok=True)
    need = {}
    for t in tasks:
        if t.needs:
            need.update(t.needs)
        elif t.tid == 'control-spoiled':
            need['five-balanced'] = (['sh', 'make.sh'], W / 'stage2' / 'balanced', W / 'stage2' / 'balanced' / 'run')
        elif t.tid.startswith('five-'):
            code = 'balanced' if 'balanced' in t.label else 'focus'
            need['five-' + code] = (['sh', 'make.sh'], W / 'stage2' / code, W / 'stage2' / code / 'run')
        elif t.tid.startswith('band-'):
            need['band'] = (['sh', 'make.sh'], W / 'stage2/even', W / 'stage2/even/run')
        elif t.tid.startswith('scalar-'):
            for path, expected, log, args in replay.scalar:
                if t.tid == 'scalar-' + log:
                    name = 'scalar-' + Path(log).stem + '-' + path.stem
                    need[name] = (['sh', 'build', str(path), str(b / name)], W / 'stage3', b / name)
        elif '-fan ' in t.label:
            code = t.label.split()[1]
            need_name = code
            src = f'{code}/cert.cpp'
            if code == 'focus' and t.tid in FOCUS_SHOW:
                need_name, src = 'focus-show', 'focus/show.cpp'
            need[need_name] = (['sh', 'build', src, str(b / need_name)], W / 'stage3', b / need_name)
    names = sorted(need)
    print('compiling', len(names), 'programs:', ' '.join(names), flush=True)
    errors = []
    def one(name):
        cmd, cwd, out = need[name]
        log = W / 'tmp' / ('build-' + name + '.log')
        with open(log, 'wb') as f:
            rc = subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, preexec_fn=limits(CAP_OTHER), env=env).returncode
        if name.startswith(('five-', 'band')) and rc == 0:
            shutil.move(str(cwd / 'run'), str(b / name))
        if rc: errors.append(name)
    threads = []
    for name in names:
        while sum(t.is_alive() for t in threads) >= jobs: time.sleep(0.2)
        th = threading.Thread(target=one, args=(name,)); th.start(); threads.append(th)
    for th in threads: th.join()
    assert not errors, ('compilation failed', errors)
    return b

FOCUS_SHOW = set()

def current_cap(jobs, jobs_file):
    """The number of replays allowed to run now: --jobs, lowered by the integer in --jobs-file if that file exists."""
    try:
        return max(1, min(jobs, int(Path(jobs_file).read_text().split()[0]))) if jobs_file else jobs
    except (OSError, ValueError, IndexError):
        return jobs

def run_tasks(tasks, ctx, jobs, status, jobs_file=None):
    lock = threading.Lock()
    # the short items that are not fan rows first, then the fan rows longest first, then the rows of stage4 longest first
    tasks = sorted(tasks, key=lambda t: (2 if t.tid.startswith('s4-row-') else 1 if '-fan ' in t.label else 0, -t.cost))
    pending = list(tasks)
    running, done = {}, []
    start = utc()
    def write_status():
        lines = [f'replay started {start}; driver pid {os.getpid()}; {len(tasks)} items; at most {current_cap(jobs, jobs_file)} at a time',
                 f'updated {utc()}; finished {len(done)} of {len(tasks)}; '
                 f'MATCH {sum(1 for t in done if t.result[0] == "MATCH")}; EXPECTED (control) {sum(1 for t in done if t.result[0] == "EXPECTED")}; '
                 f'MISMATCH {sum(1 for t in done if t.result[0] not in ("MATCH", "EXPECTED"))}',
                 'running: ' + (', '.join(f'{t.tid} (since {s})' for t, s in running.values()) or 'none'),
                 'columns: finished_at item program result cpu_seconds_measured cpu_seconds_in_log recorded_cpu_seconds max_rss_MiB details', '']
        for t in done:
            st, why, cpu, rss, logsec = t.result
            lines.append(f'{t.finished} {t.tid} {t.label.replace(" ", "_")} {st} {cpu:.2f} {"-" if logsec is None else f"{logsec:.2f}"} '
                         f'{"-" if t.recorded is None else f"{t.recorded:.2f}"} {rss:.0f} {why}'.rstrip())
        if status:
            tmp = Path(str(status) + '.tmp')
            tmp.write_text('\n'.join(lines) + '\n')
            os.replace(tmp, status)
    def worker():
        while True:
            with lock:
                if not pending: return
                if len(running) >= current_cap(jobs, jobs_file):
                    t = None
                else:
                    t = pending.pop(0)
                    running[t.tid] = (t, utc()[11:19])
                    write_status()
            if t is None:
                time.sleep(10)
                continue
            try:
                t.result = t.run(ctx)
            except Exception as e:
                t.result = ('MISMATCH', type(e).__name__ + ' ' + repr(e.args)[:300], 0.0, 0.0, None)
            with lock:
                t.finished = utc()[:19]
                del running[t.tid]
                done.append(t)
                st, why, cpu, rss, logsec = t.result
                rec = '-' if t.recorded is None else f'{t.recorded:.2f}'
                print(f'{t.finished} {t.tid} {st} cpu {cpu:.2f} (recorded {rec}) rss {rss:.0f} MiB {why}', flush=True)
                write_status()
    threads = [threading.Thread(target=worker) for _ in range(jobs)]
    for th in threads: th.start()
    for th in threads: th.join()
    bad = [t.tid for t in done if t.result[0] not in ('MATCH', 'EXPECTED')]
    with lock:
        write_status()
    return bad

def prerequisites(level):
    """Levels 2 and 3 need python-flint in this Python and a GNU C++20 compiler with __int128."""
    problems = []
    r = subprocess.run([sys.executable, '-c', 'import flint; print(flint.__version__)'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if r.returncode:
        problems.append(f'python-flint cannot be imported by {sys.executable}. Install python-flint, or run verify.py with a Python that has it.')
    else:
        print('python', sys.version.split()[0], 'python-flint', r.stdout.strip(), flush=True)
    if not shutil.which('g++'):
        problems.append('g++ was not found on the PATH.')
    else:
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 't.cpp'
            src.write_text('#include <cstdint>\nint main(){__int128 x=1;x<<=100;return int(x>>101);}\n')
            r = subprocess.run(['g++', '-std=c++20', '-O2', '-march=native', '-fsanitize=signed-integer-overflow',
                                '-fsanitize-undefined-trap-on-error', str(src), '-o', str(Path(d) / 't')],
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if r.returncode or subprocess.run([str(Path(d) / 't')]).returncode:
                problems.append('g++ could not compile and run a C++20 test program with __int128: ' + r.stdout.strip()[:300])
            else:
                v = subprocess.run(['g++', '--version'], stdout=subprocess.PIPE, text=True).stdout.splitlines()
                print('compiler', v[0] if v else 'g++', flush=True)
    if problems:
        for x in problems: print('STOP:', x, flush=True)
        print(f'level {level} not started', flush=True)
        sys.exit(2)

def replay_level(level, work, replay, rows46, fives, jobs, status, jobs_file=None):
    if work.exists() and any(work.iterdir()):
        raise SystemExit(f'working directory {work} is not empty')
    work.mkdir(parents=True, exist_ok=True)
    for p in sorted(HERE.rglob('*')):
        if p.is_file():
            q = work / p.relative_to(HERE)
            q.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(p, q)
    (work / 'tmp').mkdir()
    print('working copy', work, flush=True)
    for r in rows46:
        if r.source.name == 'show.cpp':
            FOCUS_SHOW.add(f'focus-{r.u}-{r.v}')
    tasks, env = tasks_for(level, work, replay, rows46, fives)
    b = builds(work, replay, tasks, env, current_cap(jobs, jobs_file))
    bad = run_tasks(tasks, {'bin': b}, jobs, status, jobs_file)
    print(f'level {level} replay', 'PASS: every replayed log matches its recorded log apart from times, and the controls behaved as recorded'
          if not bad else 'FAIL: ' + ' '.join(bad), utc(), flush=True)
    return not bad

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--level', type=int, choices=[1, 2, 3], default=1)
    ap.add_argument('--work', help='empty or new directory for the working copy (levels 2 and 3)')
    ap.add_argument('--jobs', type=int, default=4, help='replays and compilations at a time (default 4)')
    ap.add_argument('--status', help='status file rewritten after each replayed item')
    ap.add_argument('--jobs-file', help='optional file holding an integer that lowers --jobs while the replay runs (for shared machines)')
    ap.add_argument('--root', help=argparse.SUPPRESS)  # level 1 on another copy of this folder (used for negative controls)
    a = ap.parse_args()
    if os.nice(0) < 10: os.nice(10 - os.nice(0))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    root = Path(a.root).resolve() if a.root else HERE
    work = Path(a.work).resolve() if a.work else None   # resolved before level 1 changes the working directory
    status = Path(a.status).resolve() if a.status else None
    for p in (work, status):
        assert p is None or HERE not in p.parents, 'the working directory and status file must lie outside this folder'
    replay, rows46, fives, ok = level1(root)
    if a.level == 1 or not ok:
        sys.exit(0 if ok else 1)
    prerequisites(a.level)
    assert root == HERE
    if work is None: work = Path(tempfile.mkdtemp(prefix='verify-work-'))
    jobs_file = Path(a.jobs_file).resolve() if a.jobs_file else None
    ok = replay_level(a.level, work, replay, rows46, fives, a.jobs, status, jobs_file)
    sys.exit(0 if ok else 1)

if __name__ == '__main__':
    main()
