"""test_tables.py -- FLOAT test of Table.enclose (rigorous code path): on random rectangles (some straddling knots, s = 0, the clip range,
or degenerate to a point/line) the value enclosure must contain the exact bilinear table (Fractions) at sampled points, and the gradient
enclosure must contain one-sided difference quotients (exact rational arithmetic) taken inside the rectangle."""
import random, sys
from fractions import Fraction
from flint import arb
import ivcore as C
import load_certs as L
import load_certs32 as L32

random.seed(11)


def exact_H(T, t, s):
    t = min(max(t, T.tk[0]), T.tk[-1])
    s = min(max(s, T.sk[0]), T.sk[-1])
    i = 0
    while i < T.NT - 2 and T.tk[i + 1] < t:
        i += 1
    j = 0
    while j < T.NS - 2 and T.sk[j + 1] < s:
        j += 1
    u = (t - T.tk[i]) / (T.tk[i + 1] - T.tk[i])
    v = (s - T.sk[j]) / (T.sk[j + 1] - T.sk[j])
    V = T.V
    return V[i][j] * (1 - u) * (1 - v) + V[i + 1][j] * u * (1 - v) + V[i][j + 1] * (1 - u) * v + V[i + 1][j + 1] * u * v


def fr(x):
    return Fraction(x).limit_denominator(10 ** 15)


tables = []
_, _, tb = L.load_bip()
tables += list(tb.values())
for g in (1, 2):
    _, _, tg = L.load_graph(g)
    tables += [T for (k, T) in tg.values()]
T32, _ = L32.tables()
tables += list(T32.values())
bad = 0
nrect = 0
for T in tables:
    tmin, tmax = float(T.tk[0]), float(T.tk[-1])
    smin, smax = float(T.sk[0]), float(T.sk[-1])
    for n in range(300):
        kind = random.random()
        if kind < 0.2:   # around a knot
            t0 = float(random.choice(T.tk)) + random.uniform(-1e-3, 1e-3)
            s0 = float(random.choice(T.sk)) + random.uniform(-1e-3, 1e-3)
            wt, ws = random.choice([0, 1e-9, 1e-4, 1e-2]), random.choice([0, 1e-9, 1e-4, 1e-2])
        elif kind < 0.3:  # beyond the clip range
            t0 = random.uniform(tmax - 0.1, tmax + 0.2); s0 = random.uniform(smin - 0.2, smax + 0.2)
            wt, ws = random.uniform(0, 0.1), random.uniform(0, 0.1)
        else:
            t0 = random.uniform(tmin, tmax); s0 = random.uniform(smin, smax)
            wt, ws = random.uniform(0, 0.3), random.uniform(0, 0.3)
        TH = C.iv(t0 - wt, t0 + wt); S = C.iv(s0 - ws, s0 + ws)
        v, gt, gs = T.enclose(TH, S)
        nrect += 1
        for m in range(30):
            t = fr(t0 + wt * random.uniform(-1, 1)); s = fr(s0 + ws * random.uniform(-1, 1))
            h = exact_H(T, t, s)
            if not v.contains(arb(h.numerator) / arb(h.denominator)):
                bad += 1; print('VALUE', T.name, float(t), float(s), v, float(h))
            # difference quotients inside the rectangle
            d = Fraction(1, 10 ** 9)
            if t + d <= fr(t0 + wt):
                q = (exact_H(T, t + d, s) - h) / d
                if not gt.contains(arb(q.numerator) / arb(q.denominator)):
                    bad += 1; print('DTHETA', T.name, float(t), float(s), gt, float(q))
            if s + d <= fr(s0 + ws):
                q = (exact_H(T, t, s + d) - h) / d
                if not gs.contains(arb(q.numerator) / arb(q.denominator)):
                    bad += 1; print('DS', T.name, float(t), float(s), gs, float(q))
print('table tests: %d tables, %d rectangles, %d violations' % (len(tables), nrect, bad))
