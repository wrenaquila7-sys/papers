"""Terminal dimension certificates for the two external pre-sieves and JS.

The analytic inputs are Johnston (A.2)–(A.3) and BJS Lemma 17, taken at
left limits to match the strict upper prime cutoff.
"""
from math import isqrt
from flint import arb, ctx

ctx.prec = 192
ctx.threads = 1

# JS.  Split the twin factor at an odd integer and telescope on odd integers.
cut = 100001
prime = bytearray([1]) * cut
prime[:2] = bytes(2)
for p in range(2, isqrt(cut) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((cut - 1 - p*p)//p + 1)
log_twin = sum((arb(1) / (p * (p - 2))
                for p in range(401, cut, 2) if prime[p]), arb(0))
log_twin += arb(1) / (2 * (cut - 2))
zlog = arb(10**12).log()
assert arb(22).exp() < 4 * 10**9
upper = 1 / (1 - arb('.841') / zlog**3)
inv_lower = 1 + arb('.841') / 22**3
js = log_twin.exp() * upper * inv_lower - 1
print("JS at z >= 10^12, u >= 400; twin factor <=", log_twin.exp().str(20),
      "Mertens multipliers", upper.str(20), inv_lower.str(20), "epsilon <=", js.str(20))
assert js < arb('.0005543')

# log((p-1)/(p-2)) <= 1/(p-2). After removing 1/p the sum over odd
# integers n >= u telescopes to 1/(n0-2) <= 1/(u-2).
for name, u, eps in (("BJS/Chen", arb(10**9), arb('1.452e-7')),
                     ("Bordignon--Starichkova GRH", arb(10)**arb('4.27'), arb(1)/8137)):
    log_excess = arb('1.436e-16') / 4000 + arb('2.964e-6') / u.log() + 1/(u-2)
    bound = log_excess.exp() - 1
    print(name, "log z > 4000; lower cutoff", u.str(18), "epsilon <=", bound.str(20),
          "allowance", eps.str(20))
    assert bound < eps
assert arb('15.85').exp() / 8 > 4000
assert arb('32.7').exp() / 8 > 4000
