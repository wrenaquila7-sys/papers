"""Normalised dimension product for g(p)=1/(p-1), odd p>=13. Strict upper limit z."""
from flint import arb as R, ctx
from math import isqrt
ctx.prec=192
ctx.threads=1
cut=50000
prime=bytearray([1])*(cut+1)
prime[:2]=bytes(2)
for p in range(2,isqrt(cut)+1):
    if prime[p]:
        prime[p*p::p]=bytes((cut-p*p)//p+1)
primes=[p for p in range(13,cut+1) if prime[p]]
# T(p) is the product of (q-1)/(q-2) for 13<=q<p. For each fixed cut z
# only u=p need be considered, and the empty product contributes at most 1.
for start in (694,761,10372):
    prefix=R(1)
    largest=R(0)
    largest_before=None
    next_p=next(p for p in primes if p>=start)
    upper=R(1)
    for p in primes:
        logp=R(p).log()
        largest=largest.max(logp/prefix)
        if p==next_p and largest_before is not None:
            upper=upper.max(largest_before*prefix/R(start).log())
        prefix*=R(p-1)/(p-2)
        if p>=start:
            upper=upper.max(largest*prefix/logp)
        largest_before=largest
    if start == 10372:
        assert upper < R('1.0017')
    print('finite z',start,cut,'normalised supremum <=',upper.str(18))
# Mertens product for log z >= log(50000), Johnston (A.2),(A.3).
zerr=(1+2/(R(cut).sqrt()*R(cut).log())).max(1/(1-R('.841')/R(22)**3))
# u<=200: exact prefix evaluated at each p, and also at the boundary u=200.
prefix=R(1)
small=R(0)
primes_to_200=[p for p in range(3,201) if prime[p]]
for p in primes_to_200+[200]:
    if p>=13:
        small=small.max(R(p).log()/prefix)
    if p!=200:
        prefix*=R(p-1)/(p-2)
small*=R.const_euler().exp()/(2*R('0.6601618158'))
# u>200: tail of singular product <1.00076 (A.15);
# A.2 up to 4e9, A.3 from e^22; either gives this lower-end correction.
large=R('1.00076')*(1+R('.841')/R(22)**3)
print('large z, small u constant',small.str(18),'large u',large.str(18),'z multiplier',zerr.str(18))
print('large z all u bound', (small.max(large)*zerr).str(18))

assert small.max(large)*zerr < R('1.0017')
