"""Triangle test for a single missed class at five."""
from shadows import projections
from columns import model
def run(proof=None):
    for n,w,num in [(1,(2,4),388),(1,(3,3),358),(2,(3,4),38),(2,(4,4),38),(3,(4,4),20)]:
        real,pts,C=projections(5,[(0,0),(5*n,0),(0,5)],{w},40)
        core={(i*n,j) for i in range(6) for j in range(6-i)}
        assert len(C)==num
        nodes=[]
        for X in C:
            M=model(5,X,core,real,35,125,2,1)
            if not M.check(1,proof=proof):raise AssertionError((n,w,X,M.example))
            nodes.append(M.nodes)
        print('type, hole',n,w,'sites',len(pts),'lists',len(C),'nodes',sum(nodes),'largest',max(nodes),flush=True)
if __name__=='__main__':run()
