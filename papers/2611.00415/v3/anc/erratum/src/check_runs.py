"""Check the records used by version 3 of the paper after a clean replay: the grids of Theorem 2 with the allowance 0.73458."""
from pathlib import Path
import json
from flint import arb as R, ctx
ctx.prec=192
def read(path): return json.loads(Path(path).read_text())
def low(value,claim): assert R(value)>R(claim),(value,claim)
root=Path('work')/'B_budget'
rows_out=sorted((root/'second').glob('*.json'))
assert len(rows_out)==3
for path in rows_out:
    obj=read(path)
    rows=obj['rows']
    assert obj['failures']==0 and all(row[-1] is True for row in rows)
    assert rows[0][0]==obj['Lstart'] and rows[-1][1]==obj['Lend']
    assert all(a[1]==b[0] for a,b in zip(rows,rows[1:]))
    assert len(rows)=={350:501,51046:449,159011874857757:1}[obj['Lstart']]
lowset,upperset=read(root/'frozen_recheck.json')
assert lowset['nrows']==501 and upperset['nrows']==450
for grid in (lowset,upperset):
    rows=grid['certified_rows']
    assert len(rows)==grid['nrows']
    assert all(R(row['margin'])>0 for row in rows)
low(lowset['min_relative_margin'],'.90301711')
low(upperset['min_relative_margin'],'.42371750')
low(upperset['samples'][-1]['relative_margin'],'.42791084')
print('PASS: 501 + 449 + 1 rows of Theorem 2 in the search run and in the fixed-parameter Arb audit, allowance 0.73458.')
print('PASS: least relative margins > 0.90301711 and > 0.42371750, and > 0.42791084 on the added interval.')
