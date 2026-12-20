"""Monte Carlo estimate of half the L1 distance of f_(1/4) from 1."""

from itertools import accumulate
from math import exp, pi, sinh, sqrt
from random import Random


def heights(n, rng):
    """Sample a variance-1/2 bridge and shift its grid minimum to zero."""
    scale = (2 * n) ** -0.5
    walk = list(accumulate(rng.gauss(0.0, scale) for _ in range(n)))
    slope = walk[-1] / n
    bridge = [0.0] + [x - (i + 1) * slope for i, x in enumerate(walk[:-1])]
    low = min(bridge)
    k = bridge.index(low)
    return [x - low for x in bridge[k:] + bridge[:k]]


def estimate(paths=4000, mesh=4096, bins=256, seed=7):
    """Average the density before taking absolute values."""
    assert mesh % bins == 0
    rng = Random(seed)
    stride = mesh // bins
    totals = [0.0] * bins
    for _ in range(paths):
        w = [0.5 + h for h in heights(mesh, rng)]
        g = [1 / (v * v) for v in w]
        area = sum(g) / mesh
        # Integrate exp(y/4) P_A(y) termwise and pair j with -j.
        terms = [(j / 2, 4 * exp(-area * j * j / 4) / j)
                 for j in range(1, 17)]

        def integral(v):
            return exp(-v / 4) * (v + sum(c * sinh(r * v) for r, c in terms))

        prefactor = exp(area / 16) / (2 * sqrt(pi))
        prefix = 0.0
        for k in range(0, mesh, stride):
            # Trapezoidal integral of w^(-2) up to k/mesh.
            z = (prefix + (g[k] - g[0]) / 2) / mesh
            totals[k // stride] += prefactor * w[k] * (
                integral(z) + integral(area - z))
            prefix += sum(g[k:k + stride])

    # Reflection of the circle preserves the law from the origin.
    density = [(x + totals[-k]) / (2 * paths) for k, x in enumerate(totals)]
    return sum(abs(x - 1) for x in density) / (2 * bins)


if __name__ == "__main__":
    print(f"Estimated half L1 distance at a = 1/4 (Monte Carlo) {estimate():.6f}")
