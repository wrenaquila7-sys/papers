"""audit_inputs.py: writes the input of audit.cpp to standard output and a summary to audit_inputs.log.

The input consists of the types of placements of 5, 6, 7, 8 labels on positions up to affine bijections of F_2^3, the
168 linear bijections of F_2^3, and the sets O with 14 to 23 elements that contain a marked plane, or the marked plane
without one marked point and no plane, one from each orbit of the group that preserves the marked data, each with the
elements of that group that preserve it (Appendix A.3 of the paper)."""
from orbits import orbitlist, full, permutations, el
from itertools import permutations as perm, combinations

def audit_masks():
    for point_count in [8,9]:
        maps=list(permutations(point_count==9))
        for k in range(14,24):
            count=0
            for S,_ in orbitlist(k,point_count):
                if point_count==8 and full(S): continue
                sub=[g for g in maps if all(g[x]&S for x in el(S)[point_count:])]
                assert sub
                print(S,len(sub))
                for g in sub:print(*(x.bit_length()-1 for x in g))
                count+=1
            print('marked',point_count,k,count,file=log,flush=True)

def audit_positions():
    # Four-position dependencies determine the affine isomorphism class.
    for h in [5,6,7,8]:
        pos={}
        Q=list(combinations(range(h),4))
        for p in perm(range(h)):
            key=tuple(p[i]^p[j]^p[k]^p[l]==0 for i,j,k,l in Q)
            pos[key]=p
        print(len(pos))
        for p in pos.values():print(*p)
        print('placements',h,len(pos),file=log,flush=True)
    gl=[g for g in perm(range(8)) if not g[0] and all(g[x^y]==g[x]^g[y] for x in range(8) for y in range(8))]
    assert len(gl)==168
    print(len(gl))
    for g in gl:print(*g)
with open('audit_inputs.log','w') as log:
    audit_positions()
    audit_masks()
