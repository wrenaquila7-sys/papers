"""Branch on integers. All exclusions use exact integer linear combinations.
The LP library supplies guesses and can be replaced by any multiplier oracle.
"""
from math import floor

class Exact:
    def __init__(self):
        self.lo=[];self.hi=[];self.obj=[];self.weight=[];self.rows=[]
    def var(self,lo,hi,coef=0,weight=1):
        v=len(self.lo)
        self.lo.append(lo);self.hi.append(hi);self.obj.append(coef);self.weight.append(weight)
        return v
    def add(self,L,b):
        d={}
        for i,a in L:
            d[i]=d.get(i,0)+a
        self.rows.append(([(i,a) for i,a in d.items() if a],b))
    def solver(self):
        from scipy.optimize._highspy._core import _Highs
        h=_Highs()
        for key,val in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex')]:
            h.setOptionValue(key,val)
        h.addCols(len(self.obj),[-x for x in self.obj],self.lo,self.hi,0,[],[],[])
        ii=[];jj=[];aa=[];r=[]
        for row,b in self.rows:
            ii.append(len(jj)); r.append(b)
            for j,a in row:jj.append(j);aa.append(a)
        h.addRows(len(r),[-1.e30]*len(r),r,len(aa),ii,jj,aa)
        return h
    def proves(self,target,indices,weights,proof=None):
        # To certify obj*x < target use target > sum w_i*b_i +
        # max (obj-sum w_i*A_i)*x on the current box. Scale by d.
        d=10**9
        c=[d*x for x in self.obj]
        g=d*target
        terms=[]
        for i,a in zip(indices,weights):
            t=max(0,round(-float(a)*d))
            if t:terms.extend((int(i),t))
            row,b=self.rows[i]
            g-=t*b
            for j,k in row:c[j]-=t*k
        ok=sum(t*(u if t>0 else l) for t,l,u in zip(c,self.lo,self.hi))<g
        if ok and proof is not None:print('L',*terms,file=proof)
        return ok
    def check(self,target,limit=None,proof=None):
        from scipy.optimize._highspy._core import HighsModelStatus
        import numpy as np
        self.nodes=self.leaves=self.rays=0
        h=self.solver()
        def go():
            self.nodes+=1
            if limit and self.nodes>limit:raise TimeoutError
            h.run()
            if h.getModelStatus()==HighsModelStatus.kInfeasible:
                ok,exists,ray=h.getDualRay()
                assert exists
                # A large nonnegative multiple also refutes the objective.
                idx=np.flatnonzero(ray)
                if not self.proves(target,idx,ray[idx]*10**10,proof):raise ArithmeticError("bad ray")
                self.rays+=1
                return True
            assert h.getModelStatus()==HighsModelStatus.kOptimal
            sol=h.getSolution()
            if h.getObjectiveValue()>-target-1.e-6:
                w=np.asarray(sol.row_dual)
                idx=np.flatnonzero(w)
                if self.proves(target,idx,w[idx],proof):
                    self.leaves+=1
                    return True
            x=sol.col_value
            def score(i):
                return self.weight[i]*abs(x[i]-round(x[i]))
            i=max((j for j in range(len(x)) if self.lo[j]<self.hi[j]),key=score,default=None)
            if i is None or score(i)<1.e-7:
                self.example=[round(t) for t in x]
                return False
            a,b=self.lo[i],self.hi[i]
            k=max(a,min(b-1,floor(x[i])))
            if proof is not None:print("B",i,k,file=proof)
            for l,u in ((a,k),(k+1,b)):
                self.lo[i]=l;self.hi[i]=u
                h.changeColBounds(i,l,u)
                if not go():return False
            self.lo[i]=a;self.hi[i]=b
            h.changeColBounds(i,a,b)
            return True
        ok=go()
        if ok: assert self.nodes==2*(self.leaves+self.rays)-1
        return ok
