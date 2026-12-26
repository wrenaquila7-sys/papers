# interp.py - polynomial interpolation on 2q equally spaced nodes with a Cauchy remainder (exact matrix)
#   cell [x_c, x_{c+1}], w = step, tau = (x - midpoint)/w in [-1/2, 1/2], nodes tau_i = -(q-1/2), ..., q-1/2.
#   f analytic with |f| <= B on {z : dist(z, hull of the nodes) <= rho}:  |f - p| <= B (w/rho)^(2q) prod_i ((2i-1)/2)^2, i = 1..q.
from fractions import Fraction as Fr
from functools import lru_cache
from flint import arb, fmpq
from core import UNIT


@lru_cache(None)
def matrix(q):
    """rows j = 0..2q-1: c_j = sum_i V[j][i] f_i for the monomial coefficients of the interpolating polynomial in tau"""
    nodes = [Fr(2 * i - (2 * q - 1), 2) for i in range(2 * q)]
    V = [[Fr(0)] * (2 * q) for _ in range(2 * q)]
    for i, xi in enumerate(nodes):
        poly = [Fr(1)]
        den = Fr(1)
        for k, xk in enumerate(nodes):
            if k == i:
                continue
            den *= xi - xk
            new = [Fr(0)] * (len(poly) + 1)
            for d, c in enumerate(poly):
                new[d + 1] += c
                new[d] -= xk * c
            poly = new
        for d, c in enumerate(poly):
            V[d][i] = c / den
    prod = Fr(1)
    for i in range(1, q + 1):
        prod *= Fr(2 * i - 1, 2) ** 2
    return [[arb(fmpq(int(c.numerator), int(c.denominator))) for c in row] for row in V], arb(fmpq(int(prod.numerator), int(prod.denominator)))


def poly_coeffs(vals, q):
    """monomial coefficients (balls) of the interpolant of the 2q sample balls"""
    V, _ = matrix(q)
    res = []
    for row in V:
        s = arb(0)
        for c, f in zip(row, vals):
            s = s + c * f
        res.append(s)
    return res


def remainder(q, B, wr):
    """B (w/rho)^(2q) prod((2i-1)/2)^2 as an upper bound; wr = w/rho"""
    return (B * wr ** (2 * q) * matrix(q)[1]).upper()


def cell_range(vals, q, B, wr):
    """enclosure of f on the whole cell"""
    c = poly_coeffs(vals, q)
    r = arb(0)
    p = arb(1)
    half = arb(fmpq(1, 2))
    even = arb(0)
    s = c[0]
    for j in range(1, 2 * q):
        p = p * half
        if j % 2 == 0:
            s = s + c[j] * p * arb(half, half)      # tau^j in [0, 2^-j]
        else:
            r = r + c[j].abs_upper() * p
    return s + (r + remainder(q, B, wr)).upper() * UNIT


def quot_poly(fc, dc, remF, remD, low, q, G=5):
    """f = F/D on |tau| <= 1/2 with F = sum fc_k tau^k + [-remF, remF], D likewise, D >= low > 0:
    returns (g_0..g_G, r) with f in g(tau) + [-r, r]; g = approximate quotient (exact dyadic coefficients), f = g + (F - g D)/D"""
    g = []
    d0 = dc[0].mid()
    for k in range(G + 1):
        s = fc[k].mid()
        for i in range(k):
            s = s - g[i] * dc[k - i].mid()
        g.append((s / d0).mid())
    r = arb(0)
    for k in range(2 * q + G):
        s = fc[k] if k < 2 * q else arb(0)
        for i in range(max(0, k - 2 * q + 1), min(G, k) + 1):
            s = s - g[i] * dc[k - i]
        r = r + s.abs_upper() * arb(fmpq(1, 2 ** k))
    gm = sum((abs(x) * arb(fmpq(1, 2 ** k)) for k, x in enumerate(g)), arb(0))
    return g, ((r + remF + gm * remD) / low).upper()


def quot_range(fc, dc, remF, remD, low, q, G=5):
    """range of f = F/D on |tau| <= 1/2"""
    g, r = quot_poly(fc, dc, remF, remD, low, q, G)
    s = g[0]
    lin = arb(0)
    half = arb(fmpq(1, 2))
    p = arb(1)
    for k in range(1, G + 1):
        p = p * half
        if k % 2 == 0:
            s = s + g[k] * p * arb(half, half)
        else:
            lin = lin + abs(g[k]) * p
    return s + (lin + r).upper() * UNIT


def poly_low(co, rem):
    """lower bound of sum co_k tau^k + [-rem, rem] on |tau| <= 1/2"""
    low = co[0].lower() - rem
    for k in range(1, len(co)):
        low = low - co[k].abs_upper() * arb(fmpq(1, 2 ** k))
    return low.lower()
