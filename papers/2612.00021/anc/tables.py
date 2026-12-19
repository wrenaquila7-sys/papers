"""Generate the cosine and exponential bounds used by the period-two verifier."""
from fractions import Fraction
from math import ceil, factorial
from pathlib import Path
import struct
import sys
from four_power_check import cosine_table


def build(path):
    scale = 10**26
    with Path(path).open('wb') as output:
        cosines = cosine_table(32768)
        output.write(struct.pack('<65536i', *cosines))
        for sign in (1, -1):
            x = Fraction(sign, 10000)
            series = sum(x**j/factorial(j) for j in range(5))
            err = 2*abs(x)**5/120
            step_hi, step_lo = ceil((series+err)*scale), int((series-err)*scale)
            hi = lo = scale
            for _ in range(150001):
                weight = (hi*10**7+2*scale-1)//(2*scale)
                pressure = lo*10**10//scale
                output.write(struct.pack('<QQ', weight, pressure))
                hi = (hi*step_hi+scale-1)//scale
                lo = lo*step_lo//scale
    return cosines


if __name__ == '__main__':
    if len(sys.argv)!=2:
        raise SystemExit('Usage: python3 -B tables.py OUTPUT')
    build(sys.argv[1])
