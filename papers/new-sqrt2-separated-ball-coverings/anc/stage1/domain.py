"""Outward checks of the decimal constants in DOMAIN. Run with assertions."""
from flint import arb as A, ctx
ctx.prec = 120
pi = A.pi()
sq2 = A(2).sqrt()
upper = A('.707107')
assert A('.707') < 1/sq2 < upper
assert (1-A('.99')**2).sqrt() < A('.142')
assert A('1.142') * A('.142') / A('.99') < A('.164')
assert (pi/5).sin()**2 < A('.346')
assert A('.142')**2 + A('.328')**2 + 4*A('1.142')**2*A('.346') < 2
assert 2*(1/(1-A('.99')**2).sqrt()).atan() < pi-A('.26')

def iterate(t, data):
    t = A(t)
    prev = None
    for line in data.strip().splitlines():
        M,d,l,u,H = map(A,line.split())
        if prev is None:
            assert M == 1 and d == 0 and l == 1
        else:
            assert M > 1/prev and d < prev-upper
        assert l*l <= 2-(M-d)**2 and u > upper+(1-d*d).sqrt()
        assert H*H < 2-(u-l)**2-u*u*t*t
        print('gap', t.str(4), 'height difference at least', H.str(6))
        prev = H
    return prev

H = iterate('.19', """
1 0 1 1.7072 1.1809
.8469 .4737 1.3640 1.5878 1.3634
.7335 .6562 1.4120 1.4617 1.3857
""")
assert 1/H < A('.7217')
assert H > 2*A('.7217')*A('.5')
assert 1/sq2**2 + H/(2*sq2) > A('.143').cos()
assert (1/(1-A('.7217')**2).sqrt()).atan() < A('.966')
assert A('.19')+2*A('.143')+6*A('.966') < 2*pi
H = iterate('.26', """
1 0 1 1.7072 1.1414
.8762 .4342 1.3433 1.6080 1.3248
""")
assert 1/H < A('.7549') and H-upper > A('.6176')
assert 2-(A('.7549')-A('.6176'))**2 > A('1.4')**2
assert A('.707') * A('1.4')**2 * A('.19').sin() > A('.25')
assert A('.26').sin() > A('.25')
assert 27/(100*A(5).sqrt()) > A('.12')
print('All decimal bounds in DOMAIN passed')
