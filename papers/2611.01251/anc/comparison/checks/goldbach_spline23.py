"""Outward certificate for a rational odd quadratic profile in the signed Goldbach estimate."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
import json
from pathlib import Path
import separate_groups21 as base


def rational_spectrum(path):
    table = json.loads(path.read_text())
    coefficients = list(map(F, table['coeff']))
    step = F(table['step'])
    knots = [F(1, 2) + j*step for j in range(len(coefficients)+1)]
    assert knots[-1] == table['radius'] and step == F(1,2)
    assert sum(c*step for c in coefficients) == 1
    assert sum(c*(y*y-x*x)/2 for c,x,y in zip(coefficients,knots,knots[1:])) == 0
    numerator = defaultdict(F)
    for c, left, right in zip(coefficients, knots, knots[1:]):
        numerator[int(2*left)] += 8*c
        numerator[int(2*right)] -= 8*c
    assert sum(numerator.values())==sum(a*k*k for k,a in numerator.items())==0
    square = defaultdict(F)
    for i, a in numerator.items():
        for j, b in numerator.items():
            square[abs(i-j)] += a*b/2
            square[i+j] += a*b/2
    return knots[-1], (numerator, square)


def certify(path, denominator, inverse_b, mesh):
    radius, spectrum = rational_spectrum(path)
    width = 2*radius
    base.EPS = F(2, denominator)
    base.B = inverse_b
    base.RHO = width*base.EPS*inverse_b
    assert 0 < base.RHO < 1
    base.spectrum_coefficients = lambda: spectrum

    def density(s):
        d = max(F(1),(F(1,2)-width*base.EPS/2)*inverse_b-s)
        v = max(F(1),(inverse_b-s)/2)
        return (base.omega(d)*base.omega(v)+base.signed(d)*base.signed(v))/2

    base.pbound = density
    a = base.first()
    norm, absolute = base.bands(mesh)
    iv, I = base.iv, base.I
    lam, e, B = map(base.exact,(base.LAM,base.EPS,inverse_b))
    regular = (iv.exp((lam/2+1/lam)*base.EM+iv.exp(-100)) *
               (e*B)**(I('1.5')-lam/2-1/lam)*iv.sqrt(a)*norm/(4*iv.sqrt(iv.pi))).b
    q, q2 = I('2.4'), I('3.3')
    exceptional = (e*absolute/(4*iv.pi)*(
        2*B*iv.exp(2*base.eu(q)-q*(I('.5')-base.exact(width)*e/2)*B) +
        2*iv.exp(2*base.eu(q2)-q2*(B-1)))).b
    print('inverse gap',denominator,'inverse cutoff',inverse_b,'radius',radius,'mesh exponent',mesh,flush=True)
    print('regular',regular,'empty',exceptional,flush=True)
    upper = (I('3.440568')*(regular+exceptional)/2).b
    print('relative error at cap four',(2*(regular+exceptional)).b,'at switched cap',upper,flush=True)
    return upper

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table',type=Path)
    parser.add_argument('gap',type=int)
    parser.add_argument('inverse_b',type=F)
    parser.add_argument('--mesh',type=int,default=9)
    args=parser.parse_args()
    v=certify(args.table,args.gap,args.inverse_b,args.mesh)
    print('positive lower count certified' if v<1 else 'no positive lower count certified')
