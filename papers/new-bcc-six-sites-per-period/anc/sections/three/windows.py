import itertools

def codes():
    found=set()
    for a in itertools.product(range(2), repeat=6):
        ranges=[range(max(a[i],a[i-5]),2+min(a[i],a[i-5])) for i in range(6)]
        for b in itertools.product(*ranges):
            def relabel(i,f,d):
                return ''.join(str((k if d==1 else n-k)) for n,t in [(1,a),(2,b)] for j in range(6) for k in (t[(i+f*j-(n+1 if f<0 else 0))%6],))
            found.add(min(relabel(i,f,d) for i in range(6) for d in (1,-1) for f in (1,-1)))
    return sorted(found)
if __name__=='__main__':
    for x in codes():print(x)
