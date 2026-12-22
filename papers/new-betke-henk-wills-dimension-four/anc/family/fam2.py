# fam2.py: the family check (Proposition 9.2 and Appendix A.5 of the paper), written from the statements of the pair rule
# (9.1). Notation: F is the table T of the paper, C (printed as C_f) is the coset bound C_T, G_ij is Gamma_ij.
# CS semantics: max of sum n_l over n_l in [1, F[k_l]] subject to every pair constraint n_i + n_j <= 64 - G_ij.
# Reduction (one-line argument): G_ij <= 3 always, so a pair with F[k_i] + F[k_j] <= 61 can never be violated. Members lying in no
# pair with F[k_i] + F[k_j] >= 62 are unconstrained and sit at F[k]. The remaining members are enumerated in full.
# C_f is computed here in two ways, which are compared below: by the closed form of the coset lemma (Lemma 8.5)
# C(k) = min(48, max_{a+b<=k} Fs(a) + 2 Fs(b)), Fs(a) = min(16, max_{j<=a} F[j]) (make_C_closed, used for the check), and
# directly from the three-layer description in the proof of that lemma (make_C_def, the route that fam.c uses).
# Usage: python3 fam2.py T(1) ... T(27) [file with the ALL lines of fam.c run with verbose = 2]
import itertools, sys

def make_C_closed(F):
    Fs = [0] * 28
    for a in range(1, 28): Fs[a] = min(16, max(F[j] for j in range(1, a + 1)))
    return [min(48, max(Fs[a] + 2 * Fs[b] for a in range(0, k + 1) for b in range(0, k - a + 1))) for k in range(28)]

def make_C_def(F):
    def fq(m):
        if m == 0: return 0
        for k in range(1, 28):
            if F[k] >= m: return k
        return 10 ** 6
    q = [fq(m) for m in range(17)]
    out = []
    for k in range(28):
        best = 0
        for me in range(17):
            for m1 in range(17):
                for m2 in range(17):
                    if q[me] + max(q[m1], q[m2]) <= k: best = max(best, me + m1 + m2)
        out.append(min(48, best))
    return out

def dl(n):
    # the gain delta(n) of the strict joint count (Theorem 8.4) for one member with N_4 = n >= 1
    return min(3, (-n) % 16)

def pair_ok(ni, ki, nj, kj, C):
    G = max(dl(ni), dl(nj))
    for (a, ka, b, kb) in ((ni, ki, nj, kj), (nj, kj, ni, ki)):   # exceptional pairs (Theorem 8.6) with Q = the member b
        if b <= 29 and not (b in (14, 15, 16) and a <= C[ka]): G = 3
    return ni + nj <= 64 - G

def families(total=27):
    out = []
    def rec(s, mx, cur):
        if len(cur) >= 2: out.append(tuple(cur))
        for k in range(min(s, mx), 0, -1): rec(s - k, k, cur + [k])
    rec(total, total, [])
    return out

def cs_max(p, F, C):
    m = len(p)
    hot = [(i, j) for i in range(m) for j in range(i + 1, m) if F[p[i]] + F[p[j]] >= 62]
    inv = sorted(set([i for e in hot for i in e]))
    free = sum(F[p[i]] for i in range(m) if i not in inv)
    if not inv: return free, tuple(F[k] for k in p)
    best, arg = -1, None
    for vals in itertools.product(*[range(F[p[i]], 0, -1) for i in inv]):
        d = dict(zip(inv, vals))
        if all(pair_ok(d[i], p[i], d[j], p[j], C) for (i, j) in hot):
            s = sum(vals)
            if s > best: best, arg = s, tuple(d.get(i, F[p[i]]) for i in range(m))
    return free + best, arg

if __name__ == "__main__":
    F = [0] + [int(x) for x in sys.argv[1:28]]
    C1, C2 = make_C_closed(F), make_C_def(F)
    print("C_f closed form == definition:", C1 == C2, C1)
    res = {}
    for p in families():
        res[p] = cs_max(p, F, C1)
    bad = sorted([(v[0], p, v[1]) for p, v in res.items() if v[0] > 64], reverse=True)
    bind = sorted([(v[0], p, v[1]) for p, v in res.items() if v[0] == 64], reverse=True)
    print("families", len(res), "| CS fails", len(bad), bad[:10], "| binding", len(bind), bind)
    if len(sys.argv) > 28:      # compare with fam.c's all-families output file
        other = {}
        for line in open(sys.argv[28]):
            if line.startswith("ALL"):
                a, fam_, cs, aa = line.split()
                other[tuple(int(x) for x in fam_.strip("()").split(","))] = int(cs)
        diff = [(p, res[p][0], other.get(p)) for p in res if res[p][0] != other.get(p)]
        print("compared with", sys.argv[28], ": families in both", len(set(res) & set(other)), "| differences", len(diff), diff[:10])
