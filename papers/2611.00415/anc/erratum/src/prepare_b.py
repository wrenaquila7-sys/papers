"""Prepare the original search/IV and Arb grid auditors with two error budgets."""
from pathlib import Path
import shutil
anc=Path('source/t2/anc')
for profile,eps,c2 in [('actual','0.0017',152),('budget','0.00477',154)]:
    dest=Path('work')/('B_'+profile)
    (dest/'author').mkdir(parents=True,exist_ok=True)
    (dest/'second').mkdir(exist_ok=True)
    p=Path('author/cert_qrh_range.py')
    s=(anc/p).read_text().replace('EPS, C2 = 4.77e-3, 154',f'EPS, C2 = {eps}, {c2}')
    s=s.replace("iv.mpf('4.77e-3') * 154",f"iv.mpf('{eps}') * {c2}")
    s=s.replace('eps = 4.77e-3, C2 = 154', 'eps = 0.0017, C2 <= 152 for z >= 10372')
    if profile=='budget':
        s=s.replace(f'EPS, C2 = {eps}, {c2}', 'ERROR_BUDGET = 0.73458  # exceeds 0.0017 * 152')
        s=s.replace('EPS * C2','ERROR_BUDGET').replace(f"iv.mpf('{eps}') * {c2}", "iv.mpf('0.73458')")
    # On the appended interval certify the exact decimal 1/10 and its binary witness at once.
    s=s.replace('    lH1 = L1 / 8 + ln(lam)', '''    if L1 == 159011874857757 and lam == iv.mpf(0.1):
        lam = iv.mpf([iv.mpf('0.1').a, lam.b])
    lH1 = L1 / 8 + ln(lam)''')
    (dest/p).write_text(s)
    for p in ('cert_qrhB3.py','cert_qrhB3p.py'):
        shutil.copyfile(anc/'second'/p,dest/'second'/p)
    p=Path('audit/t2v6/audit_v6.py')
    s=(anc/p).read_text().replace("arb('0.00477')*154",f"arb('{eps}')*{c2}")
    if profile=='budget':
        s=s.replace(f"arb('{eps}')*{c2}", "arb('0.73458')")
    s=s.replace('    assert L1>=300', '''    if left == 159011874857757 and lam == arb(0.1):
        lam = lam.union(arb('0.1'))
    assert L1>=300''')
    s=s.replace("HERE/'frozen/second'", "HERE.parents[1]/'source/t2/anc/expected/second'")
    s=s.replace('WMAX=max',"""# Add one explicit closed interval overlapping the published endpoint.
LOLD=159011874857757
LNEW=162224127810051
assert arb('32.7').exp() < LOLD and arb('32.72').exp() < LNEW
GRIDS[1]['rows'].append([LOLD, LNEW, 20, 0.1, 0, True])
GRIDS[1]['Lend']=LNEW
WMAX=max""")
    s=s.replace('len(rows)==[501,449][p]','len(rows)==[501,450][p]')
    s=s.replace('        minrel=None;', "        summary['certified_rows']=[]\n        minrel=None;")
    s=s.replace('            if idx in selected:', """            summary['certified_rows'].append({
                'left':left,'right':right,'M':M,'lambda':lam,
                'margin':save_ball(margin),'relative_margin':save_ball(rel)})
            if idx in selected:""")
    s=s.replace("if k!='samples'", "if k not in ('samples','certified_rows')")
    s=s[:s.index("if __name__=='__main__':")]+"""if __name__ == '__main__':
    cells()
    out=grids()
    (HERE/'frozen_recheck.json').write_text(json.dumps(out,indent=2)+'\\n')
"""
    (dest/'audit_v6.py').write_text(s)
