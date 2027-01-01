"""RING with a required payment per non-isolated site, flexible cheap cutoff and length grid."""
from fan import *
src=Path('ring.py').read_text().split("if __name__==")[0]
src=src.replace("d0=Q('1.2')","d0=L-Q('.16')").replace('due=F(2)*cap/5-b*X/f(goal)','due=(F(2)*cap/5-b*X/f(goal))/f(fraction)')
src=src.replace('11*E(L)/6','126*E(L)/64')
src=src.replace('[1820,2040,2200,2350,2500,2650]', '[1820,2040,2150,2200,2250,2300,2350,2400,2500,2650]')
src=src.replace('[d0]+[Q(z,1000) for z in (1260,1290,1300,1305) if Q(z,1000)<L]+[L]', '[L-Q(z,1000) for z in [160,100,70,50,30,20,12,7,4,2,1,0]]')
src=src.replace('if not verify(l,d,k):outcome=False','if not verify(l,d,k):return False')
exec(src)
if __name__=='__main__':
    for v in sys.argv[1:]:
        l,y,z=v.split(',')
        L=Q(l);a=Q(y);fraction=Q(z)
        assert Q(0)<fraction<=1 and Q('.8')<L<Q('1.32')
        print(v,'passes',trial(L,a,M=80),flush=True)
