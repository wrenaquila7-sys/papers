"""Test the planar lists with two missing classes at five."""
from cross import build
from columns import model
def run(proof=None):
    for a,b,k,size in [(0,0,9,457),(0,1,45,1073),(0,2,45,1221),(1,1,25,941),(1,2,55,2149),(2,2,25,1365)]:
        real,C,t=build(a,b)
        assert (t,len(C))==(k,size)
        nodes=[]
        for X in C:
            M=model(5,X,set(),real,35,125,24,13)
            if not M.check(1,proof=proof):raise AssertionError((a,b,X,M.example))
            nodes.append(M.nodes)
        print('cross',a,b,'hole pairs',t,'lists',len(C),'nodes',sum(nodes),'largest',max(nodes),flush=True)
if __name__=='__main__':run()
