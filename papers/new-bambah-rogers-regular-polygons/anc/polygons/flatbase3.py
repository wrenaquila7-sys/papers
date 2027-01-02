from r3verify import *
for name in sorted(Path("poly3").glob('*.json')):
    r,C,P,Q,d,c,_=read(name)
    for e in edges(P):
        assert all(abs(dot(n,e))<max(dot(n,x) for x in C)-h for n,h in sides(C))
print('all base edges in interior')
