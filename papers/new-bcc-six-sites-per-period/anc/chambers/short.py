"""Check the short endpoint with outward rounding of the removed caps."""
from vertical import F, isqrt, unit, D, limit
z = F(isqrt(1270**2 * unit**2 // (4000 * 930)) + 1, unit)
assert z*z > F(635,1000)**2 / F(930,1000)
assert limit(930) < 2 * D(z) * unit
print("PASS clipped endpoint 1.270")
