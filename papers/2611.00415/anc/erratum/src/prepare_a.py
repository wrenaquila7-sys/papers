"""Build changed certificate copies from the local frozen-source snapshot.

Version 2 changes only the upper end of Lemma S4's second piece (32.7 -> 32.72) in its three certificates.
The certificates of (I4') in Appendix B are used as in version 1 and are not copied or changed here."""
from pathlib import Path
src=Path('source/t2/anc')
dst=Path('work/anc')
def read(path):
    return (src/path).read_text()
def write(path,s):
    (dst/path).write_text(s)

for p in ('second/cert_S4.py','third/t2_check/cert_S3P_K18.py','audit/t2v6/audit_s4.py'):
    write(p,read(p).replace('32.7','32.72'))
