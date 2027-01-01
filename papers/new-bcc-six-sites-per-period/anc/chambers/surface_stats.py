"""Check boundary offsets and pattern counts, independently of the C++ consumers."""
import contextlib,io
from boundary import main as disk
from annular import main as ann

table={(-1,2,6):4,(-1,1,7):5,(-1,1,8):37,(-1,1,9):93,(-1,0,8):10,
       (-1,0,9):81,(-1,0,10):365,(-1,0,11):738,(-1,0,12):952,
       (0,0,8):6,(0,0,9):16,(1,1,6):2,(1,0,7):2,(1,0,8):24,(1,0,9):69}
for (wrap,I,n),total in table.items():
    f=io.StringIO()
    with contextlib.redirect_stdout(f):
        if wrap==-1:disk(n,6-I)
        else:ann(n,I,wrap)
    rows=f.getvalue().splitlines()
    assert len(rows)==total
    for row in rows:
        z=list(map(int,row.split()))
        if wrap>=0:k=z.pop(0)
        assert len(z)==4*n
        assert max(map(abs,z[n:3*n]))<=1
        if wrap==1:
            assert any(z[i]==z[j] and z[n+i]==z[n+j]==0 for i in range(k) for j in range(k,n))
    print(wrap,I,n,total,flush=True)
