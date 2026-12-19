"""Exact lattice analogue of the optimal tilted-mass and terminal bounds."""
from fractions import Fraction as F

def inverse(cycle):
    atoms = [F()]
    for n in range(1,len(cycle)):
        atoms.append((cycle[n]-sum(atoms[j]*cycle[n-j] for j in range(1,n)))/n)
    return atoms

def cycles(atoms,N):
    out = [F()]
    for n in range(1,N+1):
        out.append((n*atoms[n] if n<len(atoms) else F())+
                   sum(atoms[j]*out[n-j] for j in range(1,min(n,len(atoms)))))
    return out

def rate(atoms):
    def mass(x):
        return sum(k*x**j for j,k in enumerate(atoms))
    lo,hi=F(1),F(2)
    assert mass(lo)<1<mass(hi)
    for _ in range(48):
        mid=(lo+hi)/2
        if mass(mid)<1:
            lo=mid
        else:
            hi=mid
    return lo,hi

checks=0
for floor,cut,total in [(2,6,21),(3,8,35),(4,13,42),(5,18,55)]:
    step=[F(j>=floor) for j in range(cut+1)]
    ref=inverse(step)
    assert all(x>=0 for x in ref)
    lo,hi=rate(ref)
    def mass(a,x):
        return sum(k*x**j for j,k in enumerate(a))
    for mode in range(5):
        cycle=step.copy()
        if mode==1:
            cycle=[v*F(3,4) for v in step]
        if mode==2:
            cycle=[v*F(1,2) for v in step]
        if mode==3:
            cycle[floor]=F(999,1000)
        if mode==4:
            cycle[cut-1]=F(999,1000)
        atoms=inverse(cycle)
        assert min(atoms)>=0
        assert cycles(atoms,cut)==cycle
        assert mass(atoms,lo)<=mass(ref,lo)<1
        if mode:
            assert mass(atoms,hi)<1
        terminal=cycles(atoms,total)[total]
        assert terminal*lo**(total-cut)<=1
        checks+=1
    tilted_survival=cycles(ref,total)[total]
    near=cycles(ref,cut+floor-1)[floor:]
    assert tilted_survival*hi**(total-floor)>=min(near)
    print('floor',floor,'cut',cut,'total',total,'root interval',
          f'{float(lo):.12f}',f'{float(hi):.12f}','step survival',f'{float(tilted_survival):.10f}')
print('exact tilted masses and terminal inequalities',checks)
