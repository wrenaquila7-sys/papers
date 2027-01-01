from itertools import permutations
from collections import Counter
def values(m):
    return [i for i in range(8) if m>>i&1]
def enc(v):
    x=(v+32)%64-32
    y=((v-x)//64+32)%64-32
    z=(v-x-64*y)//4096
    assert all(-2<=i<=2 for i in [x,y,z])
    return (x&1)+2*(y&1)+4*(z&1)
def act(m,t):
    return sum(1<<t[i] for i in values(m))
def normal(a,b):
    h=min((sum(1<<(i^u) for i in values(a)),sum(1<<(i^u) for i in values(b)),u) for u in range(8))
    r=sum((x==h[0] and y==h[1]) for x,y,u in ((sum(1<<(i^u) for i in values(a)),sum(1<<(i^u) for i in values(b)),u) for u in range(8)))==1
    return h
def transform(t):
    u,v,w,z=t
    return [(v^u if i&1 else 0)^(w^u if i&2 else 0)^(z^u if i&4 else 0) for i in range(8)]
def check():
    rows=[]
    for line in open('shapes'):
        a,b,q,f,*v=map(int,line.split())
        if q<4:continue
        n=a.bit_count();r=v[:n];s=v[n:]
        assert sorted(map(enc,r))==values(a) and sorted(map(enc,s))==values(b)
        assert f.bit_count()==q
        for i in range(64):
            if f>>i&1:
                x=i//8;y=i%8
                assert x in (0,1,2,4)
                assert any(enc(u)==y and u-v=={0:0,1:1,2:64,4:4096}[x] for u in r for v in s)
        rows.append((a,b,f))
    for j in range(0,len(rows),48):
        a,b,f=rows[j]
        target=[]
        for t in permutations([0,1,2,4]):
            tr=transform(t);g=[x^t[0] for x in tr]
            for inv in range(2):
                v,w=(a,b) if not inv else (b,a)
                z=0
                for x in values(23):
                    for y in values(a):
                        if f>>(8*x+y)&1:z|=1<<(8*g[x]+tr[(x if inv else 0)^y])
                target.append((act(v,tr),act(w,g),z))
        assert Counter(target)==Counter(rows[j:j+48])
    assert len(rows)==9600
    print(len(rows)//48,'orbits expanded')
    mset={normal(a,b)[:2] for a,b,f in rows}
    assert all((a,b) in mset for a,b in mset)
    print(len(mset),'translation classes')
    print("PASS")
if __name__=="__main__":check()
