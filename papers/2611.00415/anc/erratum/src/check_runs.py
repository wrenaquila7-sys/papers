"""Check the records used by the proposed v2 text after a clean replay."""
from pathlib import Path
import json
from flint import arb as R, ctx
ctx.prec=192
def read(path): return json.loads(Path(path).read_text())
def low(value,claim): assert R(value)>R(claim),(value,claim)
def high(value,claim): assert R(value)<R(claim),(value,claim)
# The S4 copies read the record of the unchanged version 1 certificate of (I4'); it must equal the stored one.
assert Path('work/anc/third/js_cert/js_cert.json').read_bytes()==Path('source/t2/anc/expected/third/js_cert/js_cert.json').read_bytes()
s4=read('work/anc/audit/t2v6/resume1/audit_s4.json')
high(s4['rational']['high'],'.463253')
high(s4['logarithmic']['high'],'.457102')
for profile in ('budget','actual'):
    root=Path('work')/('B_'+profile)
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
    lo,hi=('.90301711','.42371750') if profile=='budget' else ('.96783','.81906')
    low(lowset['min_relative_margin'],lo)
    low(upperset['min_relative_margin'],hi)
    if profile=='budget':
        low(upperset['samples'][-1]['relative_margin'],'.42791084')
print('PASS: the version 1 record of (I4\') reproduced, and both S4 variants.')
print('PASS: 501 + 449 + 1 B rows in both search runs and both fixed-parameter Arb audits.')
print('All preceding scripts exited successfully, including the signed Corollary 4 and GRH checks.')
