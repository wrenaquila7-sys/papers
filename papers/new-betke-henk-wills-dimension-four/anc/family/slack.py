# slack.py: per-entry room of the family check (Remark 9.3 of the paper). Uses the functions of fam2.py in this
# directory.
# For each k it raises T(k) with the other entries fixed (C_T recomputed) until the check fails, and prints the largest
# admissible value and at most two failing multisets for the first failing value. Then it tests a few joint variants.
# Run:  python3 slack.py
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam2
T = [0,1,2,4,5,6,9,10,13,20,24,26,28,30,34,39,45,49,50,51,52,53,54,55,56,58,60,64]
def worst(F):
    C = fam2.make_C_closed(F)
    bad = []
    for p in fam2.families():
        v = fam2.cs_max(p, F, C)
        if v[0] > 64: bad.append((v[0], p, v[1]))
    return bad
print("final table:", T[1:], "failures:", worst(T), flush=True)
res = []
for k in range(1, 28):
    best = T[k]
    for v in range(T[k] + 1, 65):
        F = T[:]; F[k] = v
        b = worst(F)
        if not b: best = v
        else:
            res.append((k, T[k], best, sorted(b, reverse=True)[:2])); break
    else:
        res.append((k, T[k], 64, []))
    print("k=%d T=%d max_admissible=%d first_failure=%s" % res[-1], flush=True)
# joint variants
for name, ch in [("5,6,7 -> 7,10,11", {5: 7, 6: 10, 7: 11}), ("14 -> 36", {14: 36}), ("23..27 -> 64", {23: 64, 24: 64, 25: 64, 26: 64, 27: 64}),
                 ("13 -> 32", {13: 32}), ("15 -> 41", {15: 41}), ("4 -> 6", {4: 6}), ("8 -> 14", {8: 14}), ("8 -> 15", {8: 15}),
                 ("9 -> 21", {9: 21}), ("16 -> 47", {16: 47}), ("16 -> 48", {16: 48}), ("17 -> 48", {17: 48}), ("17..22 -> 50,51,54,55,56,59", {17: 50, 18: 51, 19: 54, 20: 55, 21: 56, 22: 59})]:
    F = T[:]
    for kk, vv in ch.items(): F[kk] = vv
    b = worst(F)
    print("variant %s: %s" % (name, "PASS" if not b else "FAIL " + str(sorted(b, reverse=True)[:3])), flush=True)
