"""test_geom.py: (1) ivcore.geom point enclosures contain the 3D-vector reference (ref3d, 50 digits) at random points incl. near-degenerate
ones; (2) AD gradient enclosures on small boxes contain central finite differences of the reference; (3) box enclosures contain sampled
reference values.  FLOAT tests of a rigorous code path (a failure here would mean a bug)."""
import random, sys
import mpmath as mp
from flint import arb
import ivcore as C
import ref3d

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
NPT = int(sys.argv[2]) if len(sys.argv) > 2 else 300
RMAXF = 1.3037


def contains(ball, x):
    x = mp.mpf(x)
    lo = mp.mpf(ball.lower().str(30, radius=False)) if False else None
    # use arb containment with a decimal string of the reference value (60 digits)
    return ball.contains(arb(mp.nstr(x, 45)))


def randpt():
    r = random.random()
    if r < 0.15:  # near-degenerate arcs
        y0 = random.choice([1e-9, 1e-5, 1e-3, random.random() * 1e-2])
        y1 = random.random() * (1 - y0)
    elif r < 0.25:  # near a corner of the simplex
        y0 = 1 - random.random() * 1e-3
        y1 = random.random() * (1 - y0)
    else:
        a, b = sorted([random.random(), random.random()])
        y0, y1 = a, b - a
    R = random.random() * RMAXF if random.random() < 0.9 else random.choice([1e-6, 1e-3, RMAXF])
    perm = random.choice([(0, 1), (1, 0)])
    return R, (y0, y1)[perm[0]], (y0, y1)[perm[1]]


bad = 0
npts = 0
for n in range(NPT):
    R, y0, y1 = randpt()
    if 1 - y0 - y1 < 0:
        continue
    npts += 1
    ref = ref3d.quantities(R, y0, y1)
    g = C.geom(arb(R), arb(y0), arb(y1))
    checks = [('tau', g['tau'], ref['tau'])]
    for k in range(3):
        checks.append(('theta%d' % k, g['theta'][k], ref['theta'][k]))
        if ref['s'][k] is not None:
            checks.append(('s%d' % k, g['s'][k], ref['s'][k]))
        if ref['alpha'][k] is not None:
            checks.append(('alpha%d' % k, g['alpha'][k], ref['alpha'][k]))
    for nm, ball, x in checks:
        if x is None:
            continue
        if not contains(ball, x):
            # allow reference precision issue: compare with tolerance relative to 1e-30
            diff = abs(mp.mpf(ball.mid().str(40, radius=False)) - x)
            if diff > mp.mpf(ball.rad().str(5, radius=False)) + mp.mpf('1e-25'):
                bad += 1
                print('POINT MISMATCH', nm, R, y0, y1, ball, mp.nstr(x, 25), mp.nstr(diff, 5))
print('point tests: %d points, %d mismatches' % (npts, bad))

# gradient test: finite differences of the reference at the centre of small boxes must lie in the AD gradient enclosure
mp.mp.dps = 50
badg = 0
nb = 0
for n in range(NPT // 3):
    R, y0, y1 = randpt()
    if 1 - y0 - y1 < 2e-3 or y0 < 1e-3 or y1 < 1e-3 or R < 1e-3:
        continue
    w = 1e-3
    box = (C.iv(R - w, R + w), C.iv(y0 - w, y0 + w), C.iv(y1 - w, y1 + w))
    Rv = C.AD(box[0], [C.ONE, C.ZERO, C.ZERO])
    Y0 = C.AD(box[1], [C.ZERO, C.ONE, C.ZERO])
    Y1 = C.AD(box[2], [C.ZERO, C.ZERO, C.ONE])
    g = C.geom(Rv, Y0, Y1)
    nb += 1
    hh = mp.mpf('1e-20')
    for nm, getter in [('tau', lambda q: q['tau'])] + [('theta%d' % k, (lambda k: lambda q: q['theta'][k])(k)) for k in range(3)] + \
            [('s%d' % k, (lambda k: lambda q: q['s'][k])(k)) for k in range(3)] + [('alpha%d' % k, (lambda k: lambda q: q['alpha'][k])(k)) for k in range(3)]:
        adv = getter(g)
        pts = [(R, y0, y1)]
        for d in range(3):
            e = [0, 0, 0]; e[d] = hh
            fp = getter(ref3d.quantities(mp.mpf(R) + e[0], mp.mpf(y0) + e[1], mp.mpf(y1) + e[2]))
            fm = getter(ref3d.quantities(mp.mpf(R) - e[0], mp.mpf(y0) - e[1], mp.mpf(y1) - e[2]))
            fd = (fp - fm) / (2 * hh)
            fdb = arb(mp.nstr(fd, 30)) + arb(0, 1e-25)   # finite-difference noise ~1e-30 (h = 1e-20 at 50 digits)
            if not adv.g[d].overlaps(fdb):
                badg += 1
                print('GRAD MISMATCH', nm, d, R, y0, y1, adv.g[d], mp.nstr(fd, 20))
        # value at random points of the box
        for t in range(3):
            pr = (R + w * (2 * random.random() - 1), y0 + w * (2 * random.random() - 1), y1 + w * (2 * random.random() - 1))
            x = getter(ref3d.quantities(*pr))
            if not adv.v.contains(arb(mp.nstr(x, 30))):
                badg += 1
                print('BOXVAL MISMATCH', nm, pr, adv.v, mp.nstr(x, 20))
print('gradient/box tests: %d boxes, %d mismatches' % (nb, badg))
