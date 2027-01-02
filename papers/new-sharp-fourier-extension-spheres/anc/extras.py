from fine import *

def choices(d):
    if d<13: return [63,60,65,57,55,68,50,47,43,40,35]
    if d<24: return [53,50,55,48,57,45,42,40]
    if d<50: return [46,43,49,40,51,53,37,34]
    if d<75: return [38,40,36,42,34,32,30]
    if d<120: return [35,33,37,31,29,27,25]
    if d<160: return [31,33,29,27,25,23]
    if d<240: return [29,27,31,25,23,21]
    if d<370: return [26,24,28,22,20,18]
    return [23,25,21,27,19,17]
class Sub(Checker):
    def sub(self,l,r,full=False):
        a,h=R(l),R(r)
        d=self.S.d
        assert F(4*d,d-1)<l<r<=6 and (r<=5 or l>=5)
        g=self.gap(l,r)
        assert g>0
        J=(2*g/a).exp()
        def cost(k):
            return (top(self.E(l,k),self.E(r,k))*J).upper()
        neg=cost('-')
        x=sign(a,neg)
        # Endpoint bounds for the different homogeneous terms
        data=[(g.exp()*top(u,v)).upper() for u,v in zip(self.S.bound(l),self.S.bound(r))]
        m,n,P,B,C,D,S,T3,m4,Xi=data
        assert m>0 and n>0
        # Endpoint interpolation is only for fixed positive integrals divided by I.
        # Exterior Hölder powers and all N-dependent estimates are taken afterwards.
        m=top(m,n)
        Xi=cap(Xi,1)
        assert m<1
        U=m**((a-3)/(3*(a-2)))
        if self.S.n4: U=cap(U,(m*m4).root(6))
        err=3*U**2*T3.root(3)+3*U*T3.root(3)**2+T3+Xi**(1-3/a)
        ext2=Xi**(1-2/a)
        m,n=m+ext2,n+ext2
        m4=cap(m4+Xi**(1-4/a),1)
        assert 0<m<1 and 0<n<1 and err.is_finite()
        h2=h.bin(2)
        h3=h.bin(3)
        # penalty for energy at degree>2, valid at all b up to bcap
        bcap=R('.83') if d<=47 else R('.70')
        Z=(m-n)*h2/(bcap*h3)
        def cubic_group(i):
            u=A(i)/128
            v=(i+1)/A(128)
            t=(1-u*u).sqrt()
            return P*t**3+3*B*t*t*v+3*C*t*v*v+D*v**3-Z*u*u
        M3=cap(max(cubic_group(i).upper() for i in range(128)),S)+err
        assert M3>0
        def value(b):
            z=b*m**(-1/(a-2))
            v=m**(a/(a-2))*((1+z)**h-1-h*z-h3*z**3)
            if self.S.n4:
                add=(rem(a,h,4,m4,b) if l>=5 else h.bin(4)*m4*b**4+b**a)
                v=cap(v,h2*m*b*b+add)
            return v+h3*M3*b**3
        def barrier(k):
            b=A(k)/100
            u=value(b)
            assert k<=(83 if d<=47 else 70)
            return (1-(1+u)**(2/a)/(1+b*b)).lower(),k
        beta,k=max(barrier(k) for k in range(46,(84 if d<=47 else 71),2))
        # Verify local up to k/100 with a partition, allowing strict extension
        ratio=A(0)
        for i in range(8):
            t,b=R(i*k)/800,R((i+1)*k)/800
            ratio=top(ratio,value(b)/b**2/(((1+t*t)**(a/2)-1)/t**2 if i else a/2))
        def loss(j):
            c=F(j,100)
            v=cost(c)
            return top(4*x,(v-R(c)+2*x)/(1-R(c))),j,v
        best=(A(10),-1,A(0))
        for j in choices(d)+[16,12,8,5,2,0]:
            entry=loss(j)
            if entry[0]<best[0]: best=entry
            if best[0]+R('.0005')<beta: break
        bad,c,ec=best
        assert all(t.is_finite() for t in (neg,x,ec,bad,beta,ratio,g,m,M3,m4))
        return beta>bad and ratio<1,[d,l,r,c,k]+list(map(pr,[neg,x,ec,bad,beta,beta-bad,ratio,g,m,M3,m4]))
def build(d,mode=0):
    if d<=15: s,B,J,J4=32,100,17,14
    elif d<=46: s,B,J,J4=18,84,17,14
    elif d<=79: s,B,J,J4=13,86,17,14 if d<58 else 0
    elif d<=110: s,B,J,J4=12,90,17,0
    elif d<=200: s,B,J,J4=9,92,17,0
    else: s,B,J,J4=7,95,17,0
    if mode:
        s*=mode+1
        B+=50
        J=20
        J4=16 if d<=80 else 0
    return Sub(Fine(d,s,d//2+B,J,J4))
