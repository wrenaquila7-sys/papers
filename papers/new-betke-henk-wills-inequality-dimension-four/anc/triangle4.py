"""Four and five, proof of the two-spanning step."""
from shadows import projections
from columns import model
def run(proof=None):
    for n,w,number in [(1,(2,3),130),(2,(3,3),16)]:
        tri=[(0,0),(4*n,0),(0,4)]
        real,points,C=projections(4,tri,{w},25)
        panel={(n*x,y) for x in range(5) for y in range(5-x)}
        assert len(C)==number
        print('type',n,'individual points',len(points),'maximal lists',len(C))
        nodes=[]
        for X in C:
            M=model(4,X,panel,real,20,64,2,1)
            if not M.check(1,proof=proof):raise AssertionError((X,M.example))
            nodes.append(M.nodes)
        print('verified',len(nodes),'nodes',sum(nodes),'largest tree',max(nodes),flush=True)
        if n==1:
            L=model(4,C[28],panel,real,20,64,2,1,False)
            lo=L.lo.copy(); hi=L.hi.copy()
            assert not L.check(1)
            z=L.example
            assert all(l<=t<=h for l,t,h in zip(lo,z,hi))
            assert all(sum(z[i]*k for i,k in row)<=b for row,b in L.rows)
            assert sum(t*c for t,c in zip(z,L.obj))>=1
            T=model(4,C[28],panel,real,20,64,2,1)
            assert any(sum(z[i]*k for i,k in row)>b for row,b in T.rows)
            print("omitting the two interpolation tests admits an integer violation")
        try:projections(4,tri,{w},16)
        except ValueError:print('short boundary test fails as expected')
        else:raise AssertionError
if __name__=='__main__':run()
