from interval4 import *
def wallcells(t):
    D,U,V=normalize(*body(t))
    R=D[::2]
    W=tuple(map(neg,R))
    S=frozenset(images(W,W))
    factor=(3-t)/(3+t)
    cut={tuple(z/factor for z in x):x for x in S}
    assert set(cut)==set(images(D[1::2],D[1::2]))
    for cell in top(D,U,V):
        indexes=[i for i,p in enumerate(cell) if p in cut]
        if not indexes:yield cell
        else:
            assert len(indexes)==1 and indexes[0]!=4 and cell[4]==(0,0,0,0)
            i=indexes[0]
            p=cut[cell[i]]
            yield cell[:i]+(p,)+cell[i+1:]
            yield cell[:4]+(p,)
