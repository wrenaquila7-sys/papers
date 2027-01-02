from cert import *
# integers are hundredths of q or b
CO=[(8,590),(9,575),(10,560),(11,550),(12,545),(13,535),(14,530),(15,525),(16,520),(17,515),(19,510),(21,505),(23,500),(26,495),(36,490),(42,485),(49,480),(60,475),(74,470),(94,465),(126,460),(176,455),(259,450),(398,445)]
def qmin(d):
    return min(q for j,q in CO if d>=j)
def qend(d):
    if d<40: return 200*d+200
    return (40 if d<60 else 20 if d<100 else 10 if d<150 else 8)*100
def sign(a,E):
    power=1/a
    def good(x):
        return x**power>x**(1-power)+E*(1-x)**(1-power)
    hi=A(1)/2
    if not good(hi): return hi
    lo=A(0)
    for j in range(28):
        mid=(lo+hi)/2
        if good(mid): hi=mid
        else: lo=mid
    return hi

class Checker:
    def __init__(self,S,loose=False):
        self.S=S
        self.E=lru_cache(None)(S.E)
        self.M=lru_cache(None)(S.moments)
        self.loose=loose
    def gap(self,l,r):
        e=r-l
        p=self.S.integrals(l)[0]
        z=self.S.integrals(r)[0]
        # exterior secants
        return ((self.S.integrals(l-e)[1]/p*self.S.integrals(r+e)[1]/z).log()/4).upper()
    def point(self,l,r,cs=None,factor=1,mfactor=1):
        l,r=F(l,100),F(r,100)
        a,h=R(l),R(r)
        assert l<r and l>F(4*self.S.d,self.S.d-1)
        g=self.gap(l,r)
        assert g>0
        cost=(2*g/a).exp()*R(factor)
        def E(c):
            return (cost*top(self.E(l,c),self.E(r,c))).upper()
        neg=E('-')
        X=sign(a,neg)
        if cs==None:
            cs=[65,60,55,50,45,40,35,30,25,20,15,10,5,2,1,0,68,70,73]
        def loss(ci):
            c=R(ci)/100
            e=E(F(ci,100))
            return top(4*X,(e-c+2*X)/(1-c)),ci,e
        L,Xl=self.M(l)
        H,Xr=self.M(r)
        Xout=cap(top(Xl,Xr)*g.exp(),1)
        M={k:cap((top(m,H[k])*g.exp()+Xout**(1-k/a))*R(mfactor),1) for k,m in L.items()}
        assert all(u.is_finite() and u>0 for u in M.values())
        def th(b):
            return score(a,h,M,b)[0]
        best=max(((1-(1+th(R(b)/100))**(2/a)/(1+(R(b)/100)**2)).lower(),b) for b in range(10,96,2))
        beta,bi=best
        oc=(A(10),-1,A(0))
        for ci in cs:
            row=loss(ci)
            if row[0]<oc[0]: oc=row
            if oc[0]+R('.012')<beta: break
        bad,c,ec=oc
        # Most of the time it suffices to compare to q/2 for whole b-interval.
        ratio=A(0)
        stack=[(F(0),F(bi,100))]
        while stack:
            i,j=stack.pop()
            t,z=R(i),R(j)
            rr=(th(z)/z**2/(((1+t*t)**(a/2)-1)/t**2 if i else a/2)).upper()
            if rr<1: ratio=top(ratio,rr)
            elif j-i>F(1,200):
                mid=(i+j)/2
                stack.extend([(i,mid),(mid,j)])
            else:
                ratio=rr
                break
        assert all(t.is_finite() for t in (neg,X,ec,bad,beta,ratio,g))
        return (beta>bad and ratio<1,[self.S.d,l,r,c,bi]+list(map(pr,[neg,X,ec,bad,beta,beta-bad,ratio,g,*M.values()])))
