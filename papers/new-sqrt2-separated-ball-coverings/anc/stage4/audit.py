#!/usr/bin/env python3
"""Audit of the 89 logs of the second implementation of the search against ledger.txt.

  python3 audit.py            checks every row and prints the totals (standard library only)

For every row of ledger.txt the log in logs/ must
  - have its SHA-256 digest listed in ../SHA256SUMS (when that file is present, as in the full folder),
  - begin with the line 'degree k axis a b initial N H0 Q q penalty 0' of the row,
  - end with 'PASS axis a b scored C options L sec S', where C and L are the sums of the cells and options over the
    nodes, and C, L, the number of nodes and S equal the columns cells, options, nodes and cpu_seconds,
  - describe a complete depth-first tree: the root has depth 0 and the denominators N and H0 of the row and the interval
    [a, b] rounded outwards to units of 2^-42 (for the logs of four.cpp and six*.cpp, which print the interval of each
    node), each node is either exhausted (no live option after its passes) or has children, the children of a node
    either halve its interval at the midpoint with the same denominators, or keep its interval and double the angular
    denominator, the height denominator or both, and no node has more options than its parent's live options times
    the number of children of one cell. The logs of search0.cpp do not print the interval of a node. For them the
    tree is rebuilt from the refinement and splitting rules of search0.cpp, and it must use every node exactly once.
  - have per-node counts with 0 <= cells <= options <= 17 cells and live option counts that never increase from one
    pass to the next.
The root counts must equal the columns root_cells and root_options. The columns matched_cells and matched_options must
equal the root counts for the logs of four.cpp and six*.cpp, and the last two numbers of the line of roots.txt for the
logs of search0.cpp (whose first two numbers are the root counts), and they must equal main_root_cells and
main_root_options. The rows must cover [707106, 950000] at degree four and [707106, 897000] at degree six without gaps
or overlaps, using the column credited_b. The checks against the coverage tables and the logs of the main programs
are made by verify.py.

Exit status 0 when every row passes, 1 otherwise (every failing row is reported).
"""
import hashlib, re, sys
from pathlib import Path

K = 2 ** 42
COLUMNS = ('degree a b credited_b program N H0 Q source main_root_cells main_root_options root_cells root_options '
           'matched_cells matched_options main_cells main_options cells options nodes cpu_seconds log').split()
SOURCES = ['search0.cpp', 'four.cpp'] + [f'six{j}.cpp' for j in range(1, 8)]
NODE = re.compile(r'(?:interval (\d+) (\d+) )?depth (\d+) n (\d+) h (\d+) wedges (\d+) opts (\d+)((?: -> (?:[0-9]+:)?\d+)*) CPU ([0-9.]+)')
ENDS = {'4': (707106, 950000), '6': (707106, 897000)}
COUNT = {'4': 47, '6': 42}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read_ledger(folder):
    rows = []
    lines = [x for x in (folder / 'ledger.txt').read_text().splitlines() if x and not x.startswith('#')]
    assert lines[0].split() == COLUMNS, 'ledger.txt: unexpected header'
    for x in lines[1:]:
        f = x.split()
        assert len(f) == len(COLUMNS), ('ledger.txt: wrong number of fields', x)
        rows.append(dict(zip(COLUMNS, f)))
    return rows


def check_log(lines, r):
    """Check one log. Returns (root cells, root options, cells, options, nodes, seconds)."""
    k, a, b, n, h, q = r['degree'], r['a'], r['b'], int(r['N']), int(r['H0']), r['Q']
    legacy = r['source'] == 'search0.cpp'
    assert lines, 'empty log'
    assert lines[0] == f'degree {k} axis {a} {b} initial {n} {h} Q {q} penalty 0', ('first line', lines[0])
    cert = re.fullmatch(fr'PASS axis {a} {b} scored (\d+) options (\d+) sec ([0-9.]+)', lines[-1])
    assert cert, ('last line is not the PASS line of the row', lines[-1])
    nodes = []
    for x in lines[1:-1]:
        m = NODE.fullmatch(x)
        assert m, ('unexpected line', x)
        assert (m[1] is None) == legacy, ('interval field present or missing', x)
        L, R, d, N, H, w, t = (int(v or 0) for v in m.groups()[:7])
        path = [t] + [int(s.split(':')[-1]) for s in m[8].split(' -> ')[1:]]
        assert 0 <= w <= t <= 17 * w, ('cells and options', x)
        assert all(u >= v for u, v in zip(path, path[1:])), ('live options increase', x)
        nodes.append((L, R, d, N, H, w, t, path[-1]))
    assert nodes, 'no node'
    assert sum(z[5] for z in nodes) == int(cert[1]), ('cells do not add up to the PASS line', sum(z[5] for z in nodes), cert[1])
    assert sum(z[6] for z in nodes) == int(cert[2]), ('options do not add up to the PASS line', sum(z[6] for z in nodes), cert[2])
    assert nodes[0][2:5] == (0, n, h), ('root node', nodes[0])
    assert nodes[-1][-1] == 0, ('last node not exhausted', nodes[-1])
    bounds = int(a) * K // 10 ** 6, -(-int(b) * K // 10 ** 6)
    if legacy:
        # search0.cpp prints depth, denominators and counts but no interval: rebuild the tree from its rules
        def rebuild(ix, x, y, d, N, H, limit):
            assert ix < len(nodes), ('log ends inside the tree', ix)
            l, rr, j, u, v, c, t, left = nodes[ix]
            assert (j, u, v) == (d, N, H) and t <= limit, ('node does not follow the schedule of search0.cpp', ix + 2, nodes[ix])
            ix += 1
            if not left:
                return ix
            if ((N >= 4 * n and y - x > 4 * K // 1000) or
                    (N >= 8 * n and y - x > 12 * K // 10000) or
                    (left >= 170000 and N >= 2 * n and y - x > 2 * K // 1000)):
                z = (x + y) // 2
                return rebuild(rebuild(ix, x, z, d + 1, N, H, left), z, y, d + 1, N, H, left)
            F = G = 2
            if not d or left > 70000:
                if not d or 5 * H < N:
                    F = 1
                else:
                    G = 1
            return rebuild(ix, x, y, d + 1, N * F, H * G, left * F ** 3 * G ** 2)
        used = rebuild(0, *bounds, 0, n, h, 10 ** 12)
        assert used == len(nodes), ('nodes left over after the tree', used, len(nodes))
    else:
        assert nodes[0][:2] == bounds, ('root interval', nodes[0][:2], bounds)

        def visit(i):
            L, R, d, N, H, w, t, live = nodes[i]
            assert L < R, ('empty interval', i + 2)
            i += 1
            if not live:
                return i
            assert i < len(nodes), ('log ends inside the tree', i + 1)

            def child(index, x, y):
                assert index < len(nodes), ('log ends inside the tree', index + 1)
                l, r_, j, u, v, _, opts, _ = nodes[index]
                assert (l, r_, j) == (x, y, d + 1), ('child interval or depth', index + 2, nodes[index])
                assert u in (N, 2 * N) and v in (H, 2 * H), ('child denominators', index + 2, nodes[index])
                assert opts <= live * (u // N) ** 3 * (v // H) ** 2, ('child has too many options', index + 2, nodes[index])
                return visit(index)
            if nodes[i][:2] == (L, R):
                assert nodes[i][3:5] != (N, H), ('child neither refines nor splits', i + 2, nodes[i])
                return child(i, L, R)
            mid = nodes[i][1]
            assert L < mid < R and mid == (L + R) // 2, ('split not at the midpoint', i + 2, nodes[i])
            j = child(i, L, mid)
            assert j < len(nodes), ('log ends after the left half of a split', j + 1)
            assert nodes[i][3:5] == nodes[j][3:5] == (N, H), ('a split changed the denominators', i + 2, j + 2)
            return child(j, mid, R)
        used = visit(0)
        assert used == len(nodes), ('nodes left over after the tree', used, len(nodes))
    return nodes[0][5], nodes[0][6], int(cert[1]), int(cert[2]), len(nodes), cert[3]


def audit(folder=None, quiet=False):
    """Audit the folder (default: the folder of this file). Returns a dictionary of totals.
    Raises AssertionError listing every failing row."""
    folder = Path(folder or Path(__file__).resolve().parent)
    say = (lambda *x: None) if quiet else print
    rows = read_ledger(folder)
    digests = {}
    top = folder.parent / 'SHA256SUMS'
    if top.is_file():
        for line in top.read_text().splitlines():
            h, p = line.split('  ', 1)
            digests[p] = h
    roots = {}
    for line in (folder / 'roots.txt').read_text().splitlines():
        name, *data = line.split()
        assert name not in roots, ('roots.txt: repeated row', name)
        roots[name] = tuple(map(int, data))
    failures = []
    totals = {}
    seen = set()
    for r in rows:
        key = r['degree'] + '.' + r['a']
        line = roots.pop(key, None)
        try:
            assert key not in seen, 'repeated row'
            seen.add(key)
            assert r['degree'] in ENDS and r['source'] in SOURCES, ('degree or source', r['degree'], r['source'])
            stem = r['source'][:-len('.cpp')]
            assert r['log'] == f'logs/{key}.{stem}.log', ('log name', r['log'])
            log = folder / r['log']
            if digests:
                assert sha(log) == digests.get('stage4/' + r['log']), 'digest differs from SHA256SUMS'
            w0, t0, c, o, nodes, sec = check_log(log.read_text().splitlines(), r)
            assert (w0, t0) == (int(r['root_cells']), int(r['root_options'])), ('root counts', w0, t0)
            assert (c, o, nodes) == (int(r['cells']), int(r['options']), int(r['nodes'])), ('totals', c, o, nodes)
            assert float(sec) == float(r['cpu_seconds']), ('CPU seconds', sec, r['cpu_seconds'])
            matched = (int(r['matched_cells']), int(r['matched_options']))
            if r['source'] == 'search0.cpp':
                assert line is not None, 'row missing from roots.txt'
                raw0, raw1, kept0, kept1 = line
                assert (raw0, raw1) == (w0, t0), ('roots.txt root counts', raw0, raw1)
                assert (kept0, kept1) == matched, ('roots.txt matched counts', kept0, kept1)
            else:
                assert line is None, 'roots.txt has a line for a row not made with search0.cpp'
                assert matched == (w0, t0), ('matched counts differ from the root counts', matched)
            assert matched == (int(r['main_root_cells']), int(r['main_root_options'])), ('matched counts differ from the main programs', matched)
            cb = int(r['credited_b'])
            assert int(r['a']) < cb <= int(r['b']), 'credited_b'
            assert cb == int(r['b']) or (key, r['b'], cb) == ('4.920000', '926000', 922000), 'credited_b differs from b'
            t = totals.setdefault(r['degree'], dict(rows=0, cells=0, options=0, seconds=0.0, matched_cells=0, matched_options=0,
                                                   main_cells=0, length=0, nodes=0, ends=[]))
            t['rows'] += 1
            t['cells'] += c
            t['options'] += o
            t['seconds'] += float(sec)
            t['matched_cells'] += matched[0]
            t['matched_options'] += matched[1]
            t['main_cells'] += int(r['main_cells'])
            t['nodes'] += nodes
            t['ends'].append((int(r['a']), cb))
        except AssertionError as e:
            failures.append(f'{key} {r["source"]}: ' + (repr(e.args)[:400] if e.args else 'assertion failed'))
        except (OSError, ValueError) as e:   # a missing or unreadable log, or a field that is not a number
            failures.append(f'{key} {r["source"]}: {type(e).__name__}: {e}'[:400])
    if roots:
        failures.append('roots.txt has lines for rows that are not in ledger.txt: ' + ' '.join(sorted(roots)))
    for k, (start, end) in ENDS.items():
        t = totals.get(k)
        if not t:
            failures.append(f'degree {k}: no row passed')
            continue
        ends = sorted(t.pop('ends'))
        high = start
        for u, v in ends:
            if u > high:
                failures.append(f'degree {k}: [{high},{u}] is not covered by a row that passed')
            elif u < high:
                failures.append(f'degree {k}: rows overlap at {u}')
            high = max(high, v)
        if high != end:
            failures.append(f'degree {k}: the rows that passed end at {high}, not {end}')
        if t['rows'] != COUNT[k] and not failures:
            failures.append(f'degree {k}: {t["rows"]} rows, expected {COUNT[k]}')
        t['length'] = high - start
    if failures:
        for x in failures:
            say('FAIL', x)
        raise AssertionError(f'{len(failures)} failures: ' + ' | '.join(failures)[:3000])
    s = {k: sum(t[k] for t in totals.values()) for k in ('rows', 'cells', 'options', 'seconds', 'matched_cells', 'matched_options', 'nodes')}
    s['seconds'] = round(s['seconds'], 2)
    s['by_degree'] = totals
    for k in ('4', '6'):
        t = totals[k]
        say(f'degree {k}: {t["rows"]} rows cover [{ENDS[k][0]},{ENDS[k][1]}], {t["nodes"]} nodes, {t["cells"]:,} cells, '
            f'{t["options"]:,} options, {t["seconds"]:,.2f} CPU seconds; first grids {t["matched_cells"]:,} cells and '
            f'{t["matched_options"]:,} options, equal to those of the main programs')
    say(f'all: {s["rows"]} rows, {s["cells"]:,} cells, {s["options"]:,} options, {s["seconds"]:,.2f} CPU seconds; '
        f'first grids {s["matched_cells"]:,} cells and {s["matched_options"]:,} options')
    say('audit PASS')
    return s


if __name__ == '__main__':
    try:
        audit()
    except AssertionError as e:
        print('audit FAIL:', str(e)[:300])
        sys.exit(1)
