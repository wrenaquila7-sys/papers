# sec_ref.py: a second program for the section check (Proposition 5.11 and Appendix A.3 of the paper), written
# separately from sec3.py.
# Plane coordinates as in sec3.py. T = conv{(0,0),(3,0),(alpha,3)} for alpha = 1, 2. The half-planes of T are computed
# from its vertices by cross products. For an integer eta = 0 mod 3, eta != 0, and b in Z^2, the section at an integer
# height j strictly between 0 and eta is
#     S_j = {p in Z^2 : |eta| p - |j| b lies in (|eta| - |j|) T}.
# The pair (eta, b) is admissible if |S_j| <= 1 for every j not divisible by 3 and, for every j divisible by 3, every
# p in S_j makes (j, p) admissible. There is no condition on the number of points of S_j when 3 divides j.
# Admissibility depends only on b modulo eta, and the program lists the admissible b modulo |eta| for every eta with
# 3 <= |eta| <= HMAX. It prints one line for each eta = +-3, +-6 and for each further eta with an admissible b.
# Two controls follow for each alpha: the sets S_j are compared for b and b + eta w (200 random cases, they must differ
# by the translation j w), and the numbers |S_1|, |S_2| for eta = 3 are printed for every b modulo 3.
# Exact integer arithmetic only (Python standard library).
# Usage: python3 sec_ref.py [HMAX]   (default HMAX = 30)
import sys
import random
from functools import lru_cache

def halfplanes(verts):
    # list of (a1, a2, c) with a1*x + a2*y <= c describing conv(verts)
    n = len(verts)
    area2 = sum(verts[i][0]*verts[(i+1) % n][1] - verts[(i+1) % n][0]*verts[i][1] for i in range(n))
    if area2 < 0:
        verts = verts[::-1]
    hp = []
    for i in range(n):
        (x1, y1), (x2, y2) = verts[i], verts[(i+1) % n]
        # the inside is to the left of the edge from (x1, y1) to (x2, y2):
        # (y2-y1)*x - (x2-x1)*y <= (y2-y1)*x1 - (x2-x1)*y1
        a1, a2 = (y2-y1), -(x2-x1)
        hp.append((a1, a2, a1*x1 + a2*y1))
    return hp

def make(alpha):
    verts = [(0, 0), (3, 0), (alpha, 3)]
    hp = halfplanes(verts)
    def S(eta, b, j):
        E, J = abs(eta), abs(j)
        c = E - J
        # p lies in S_j iff q = E*p - J*b lies in c*T. The vertices of the section are (c*v + J*b)/E.
        xs = [c*v[0] + J*b[0] for v in verts]
        ys = [c*v[1] + J*b[1] for v in verts]
        lo_x, hi_x = min(xs)//E - 1, -((-max(xs))//E) + 1
        lo_y, hi_y = min(ys)//E - 1, -((-max(ys))//E) + 1
        pts = []
        for px in range(lo_x, hi_x + 1):
            for py in range(lo_y, hi_y + 1):
                q1, q2 = E*px - J*b[0], E*py - J*b[1]
                if all(a1*q1 + a2*q2 <= c*cc for (a1, a2, cc) in hp):
                    pts.append((px, py))
        return pts
    @lru_cache(maxsize=None)
    def adm(eta, b0, b1):
        E = abs(eta)
        b = (b0 % E, b1 % E)
        if b != (b0, b1):
            return adm(eta, b[0], b[1])
        sgn = 1 if eta > 0 else -1
        for J in range(1, E):
            j = sgn*J
            pts = S(eta, b, j)
            if J % 3 != 0:
                if len(pts) > 1:
                    return False
            else:
                for p in pts:
                    if not adm(j, p[0], p[1]):
                        return False
        return True
    return adm, S

if __name__ == '__main__':
    HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    for alpha in (1, 2):
        adm, S = make(alpha)
        for E in range(3, HMAX + 1, 3):
            for eta in (E, -E):
                good = [(b0, b1) for b0 in range(E) for b1 in range(E) if adm(eta, b0, b1)]
                if E <= 6 or good:
                    print(f"alpha={alpha} eta={eta}: admissible b mod |eta| = {good}", flush=True)
        # control 1: translating b by eta*w translates S_j by j*w
        random.seed(1)
        for _ in range(200):
            E = random.choice([3, 6, 9])
            eta = random.choice([E, -E])
            J = random.randrange(1, E)
            j = J if eta > 0 else -J
            b = (random.randrange(-20, 20), random.randrange(-20, 20))
            w = (random.randrange(-3, 4), random.randrange(-3, 4))
            s1 = sorted(S(eta, b, j))
            s2 = sorted(S(eta, (b[0] + eta*w[0], b[1] + eta*w[1]), j))
            assert s2 == sorted((p[0] + j*w[0], p[1] + j*w[1]) for p in s1), (eta, b, j, w)
        print(f"alpha={alpha}: translation control passed (200 random cases)")
        # control 2: |S_1| and |S_2| for eta = 3 and every b modulo 3
        cnt = {}
        for b0 in range(3):
            for b1 in range(3):
                cnt[(b0, b1)] = (len(S(3, (b0, b1), 1)), len(S(3, (b0, b1), 2)))
        print(f"alpha={alpha}: eta=3 (|S_1|,|S_2|) by b mod 3: {cnt}")
