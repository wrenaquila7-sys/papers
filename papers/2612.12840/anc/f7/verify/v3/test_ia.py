import numpy as np, mpmath as mp, math
from ia import IV, sin, cos, atan, PI, J, jsin, jcos, jatan
mp.mp.dps = 50
rng = np.random.default_rng(1)

def check(name, f_iv, f_mp, xs, lo_hi=False):
    bad = 0
    wmax = 0
    for x in xs:
        r = f_iv(np.array([x]))
        t = f_mp(mp.mpf(float(x)))
        if not mp.mpf(float(r.lo[0])) <= t <= mp.mpf(float(r.hi[0])):
            bad += 1
        wmax = max(wmax, float(r.hi[0] - r.lo[0]))
    print('%-6s %d points: violations %d, max width %.2e' % (name, len(xs), bad, wmax))
    return bad
xs = np.concatenate([rng.uniform(-math.pi / 2 + 1e-09, math.pi, 3000), [0.0, math.pi / 2, math.pi, -1.5707963267948, 1e-300, 3.14159]])
b = check('sin', sin, mp.sin, xs) + check('cos', cos, mp.cos, xs)
ys = np.concatenate([rng.normal(0, 3, 2000), 10 ** rng.uniform(-10, 10, 1000), -10 ** rng.uniform(-10, 10, 1000), [0.0, 1.0, -1.0, 1e+300]])
b += check('atan', atan, mp.atan, ys)
bad = 0
for it in range(500):
    a = rng.uniform(-1.5, 3.1)
    w = 10 ** rng.uniform(-8, 0)
    c = min(a + w, 3.14159)
    X = IV(np.array([a]), np.array([c]))
    for f, fm in ((sin, mp.sin), (cos, mp.cos), (atan, mp.atan)):
        r = f(X)
        for t in np.linspace(a, c, 7):
            v = fm(mp.mpf(float(t)))
            if not mp.mpf(float(r.lo[0])) <= v <= mp.mpf(float(r.hi[0])):
                bad += 1
print('interval sin/cos/atan containment: violations', bad)
b += bad
bad = 0
for it in range(3000):
    a1, a2 = sorted(rng.normal(0, 10, 2))
    b1, b2 = sorted(rng.normal(0, 10, 2))
    A = IV(np.array([a1]), np.array([a2]))
    B = IV(np.array([b1]), np.array([b2]))
    for op, f in (('+', lambda x, y: x + y), ('-', lambda x, y: x - y), ('*', lambda x, y: x * y)):
        r = f(A, B)
        for s in rng.uniform(0, 1, 3):
            for t in rng.uniform(0, 1, 3):
                x = mp.mpf(a1) + (mp.mpf(a2) - mp.mpf(a1)) * s
                y = mp.mpf(b1) + (mp.mpf(b2) - mp.mpf(b1)) * t
                v = f(x, y)
                if not mp.mpf(float(r.lo[0])) <= v <= mp.mpf(float(r.hi[0])):
                    bad += 1
    if not b1 <= 0 <= b2:
        r = A / B
        x = mp.mpf(a1)
        y = mp.mpf(b2)
        if not mp.mpf(float(r.lo[0])) <= x / y <= mp.mpf(float(r.hi[0])):
            bad += 1
print('arithmetic containment violations', bad)
b += bad
bad = 0
for it in range(300):
    a = rng.uniform(-1.4, 1.4)
    w = 10 ** rng.uniform(-6, -1)
    X = IV(np.array([a]), np.array([a + w]))
    x = J.var(X, 0, 1, order=2)
    f = jsin(x) * jatan(x * x)
    for t in np.linspace(a, a + w, 5):
        t = mp.mpf(float(t))
        d1 = mp.diff(lambda u: mp.sin(u) * mp.atan(u * u), t)
        d2 = mp.diff(lambda u: mp.sin(u) * mp.atan(u * u), t, 2)
        if not mp.mpf(float(f.g[0].lo[0])) <= d1 <= mp.mpf(float(f.g[0].hi[0])):
            bad += 1
        if not mp.mpf(float(f.h[0][0].lo[0])) <= d2 <= mp.mpf(float(f.h[0][0].hi[0])):
            bad += 1
print('AD first/second derivative containment violations', bad)
b += bad
print('TOTAL violations', b)
