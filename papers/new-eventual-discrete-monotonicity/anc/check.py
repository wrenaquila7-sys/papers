#!/usr/bin/env python3
"""Reproduce the rational comparisons in Sections 4-7 with Python 3."""

import argparse
from fractions import Fraction as F


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def upper(x, places=9):
    """Format a strict upper bound, with no floating point conversion."""
    scale = 10 ** places
    units = (x * scale) // 1 + 1
    return f"{units // scale}.{units % scale:0{places}d}"


def cubic(r):
    return r**3 + 9*r**2 + 9*r + 1


def endpoint(Q):
    rho = 1 + F(1, Q)
    alpha = rho**3 - 1
    return rho, alpha, (Q + 1)*alpha


def widths():
    # The integral coordinates, including the choice of which width to cap.
    require(48 < 7**3 and 4*12 < 7**2 and 1+7+F(48, 7) < 15,
            "integral widths at the split at 7")
    for x in (F(1), F(48, 7)):
        require(F(3, 2)*(1+x) + 12/x <= 15, "width 15")
    # The triangular coordinates. P is the upper bound for the product.
    h = F("1.30")
    P = F("13.2")
    require(6*h**3 <= P and 3*h**3 <= F("6.6"), "clipped volume")
    require(8*P < 5**3 and 2*P < 6**2, "bounds on the common cap")
    for t in (F(3), F(5)):
        require(5*t/4 + 4*P/t**2 < 10, "first coordinate capped")
    for t in (F(3), F(6), F("6.6")):
        require(t + 1 + P/t < 10, "second or third coordinate capped")
    require(2+1+F("6.6") == F("9.6") < 10, "third, small second width")


def planar(Q):
    rho = 1 + F(1, Q)
    alpha = rho**2 - 1
    require(2*(Q+1)*alpha*(4*rho-1) < 13, "planar bound on qL")
    require(13*Q < 14*(Q-13), "planar bound on qw")
    mu = F(Q, Q-15)
    require(mu < F("1.007") and Q*(mu-1) < 16, "planar cover")
    require(3*mu/2 < F("1.52") and 3*16 == 48, "planar order")
    bound = 6*F("1.52")**2 * 48*alpha
    require(bound < 1, "planar contradiction")
    print(f"Planar Q={Q}: total < {upper(bound)}")


def bootstrap(Q, t1, t2, t3, t4, H):
    """The printed successive bounds on w and then on u(b)^(1/3)."""
    rho, alpha, S = endpoint(Q)
    require(3*S*(6*rho-1) < 46, "initial bound on qL")
    require(F(138, Q) < t1**2, "first w bound")
    require(46*(1+t1+t1*t1)/Q < t2**2, "second w bound")
    qL = 3*S*(2*rho/(1-t2)-1)
    if Q == 5000:
        require(qL < F("11.3"), "improved qL")
        qL = F("11.3")
    require(qL*(1+t2+t2*t2)/Q < t3**2, "third w bound")
    u = t3**3 + 3*alpha*(6*rho-1)/Q
    require(u < t4**3, "bound on u(b)")
    require(H*t4 < 2, "increase of the derivative bound for h >= 1")
    print(f"Q={Q}: initial qL < 46, u(b) < {upper(u)}")


def G(t, low, H, rho):
    return t**2*(3*low-H*t)*(1-t)**2/(2*rho-1+t)


def margin(Q, W, low, H):
    rho, _, S = endpoint(Q)
    return G(W, low, H, rho) - 3*S/Q


def substitution(Q, W, low, H, J):
    """Equations (5.5) and (5.6)."""
    _, alpha, S = endpoint(Q)
    c = 1 - W - F(1, Q)
    k = (J+1)*c - 1
    require(0 < W < 1 and k > 0 and 3*low-H*W > 0, "denominators")
    fraction = alpha + S*W/((1-W)*(3*low-H*W))
    return k, fraction


def main_total(J):
    Q = 5000
    rho, alpha, S = endpoint(Q)
    require((rho, alpha, S) == (F("1.0002"), F("0.000600120008"),
                                F("3.001200160008")), "endpoint 5000")
    w = F("0.051")
    for new in (F("0.031"), F("0.028")):
        z = 1/(1-w)
        require(z*S*(2*rho*z-1)/(Q*(1-5*w)) < new**2, "strong w bound")
        w = new
    require(15/(3-15*w) < 6 and 2/(1-w) < 3 and 2/w > 6+3+1,
            "increase of G at 5000")
    W = F("0.0275026")
    require(W < w and margin(Q, W, 1, 15) > F(1, 10**10), "G at 5000")
    k, fraction = substitution(Q, W, 1, 15, J)
    first, second = cubic(J/k), cubic((J+1)/k)
    total = J*alpha*first + fraction*second
    if J == 10:
        f, a, b = map(F, ("0.03340259", "20.954805", "24.256970"))
        require(k == F("9.6952714") and fraction < f and first < a and second < b,
                "outward bounds at 5000")
        require(total < J*alpha*a + f*b < F("0.936"), "printed total at 5000")
    return total


# V^(1/3) from and to, W, lower bound for 10^9 times the margin, upper bound for T.
ROWS = (
    ("1",    "1.08", "0.039491", 142, "0.914784"),
    ("1.08", "1.14", "0.037549",  92, "0.926908"),
    ("1.14", "1.19", "0.036276", 109, "0.948686"),
    ("1.19", "1.23", "0.035313", 154, "0.965315"),
    ("1.23", "1.26", "0.034597",  62, "0.975864"),
    ("1.26", "1.28", "0.034089",  42, "0.979764"),
    ("1.28", "1.30", "0.033763",  37, "0.994748"),
    ("1.30", None,   "0.033447", 129, "0.975374"),
)


def sharper():
    Q, H, J = 2500, 10, 8
    rho, alpha, S = endpoint(Q)
    require((rho, alpha, S) == (F("1.0004"), F("0.001200480064"),
                                F("3.002400640064")), "endpoint 2500")
    t = F("0.077")
    require(2/t - H/(3-H*t) - 2/(1-t) - 1 > 0, "increase of G at 2500")
    previous = F(1)
    for i, (lo, hi, candidate, floor, ceiling) in enumerate(ROWS, 1):
        low, W = F(lo), F(candidate)
        require(previous == low and 1 <= low <= F("1.30"), "interval coverage")
        diff = margin(Q, W, low, H)
        require(0 < W < t and diff*10**9 >= floor > 0, f"G in row {i}")
        k, fraction = substitution(Q, W, low, H, J)
        periodic = cubic((J+1)/k)
        if hi is None:
            require(i == len(ROWS) and low == F("1.30"), "unbounded interval")
            factor = periodic
            previous = None
        else:
            previous = F(hi)
            require(low < previous <= F("1.30"), "finite interval")
            pairs = 8*previous**3*(1+(1+F(J, Q))/k)**3
            factor = min(periodic, pairs)
        total = J*alpha*cubic(J/k) + fraction*factor
        require(total < F(ceiling) < 1, f"total in row {i}")
        print(f"  row {i}: margin x 10^9 >= {floor}, total < {upper(total)}")
    require(previous is None, "last interval must extend to infinity")


def verify():
    widths()
    planar(2500)
    planar(5000)
    bootstrap(5000, F("0.167"), F("0.105"), F("0.051"), F("0.06"), 15)
    print(f"  J=10: total < {upper(main_total(10))}")
    bootstrap(2500, F("0.236"), F("0.155"), F("0.077"), F("0.081"), 10)
    sharper()
    require(F(27, 14) < 2 and cubic(2) == 63, "power bound, cubic")
    require(6*F(9, 7)+1 == F(61, 7) < 9 and 63*9 == 567 < 9**3 == 729,
            "power bound, last step")
    require(main_total(3) > 1, "the three-step control unexpectedly passed")
    print("Control rejected as required: three steps give a total above 1.")
    require(all(margin(2499, F(w), F(lo), 10) < 0 for lo, _, w, _, _ in ROWS),
            "a 2499 control unexpectedly passed")
    print("Control rejected as required: all eight unchanged W tests fail at 2499.")
    print("All checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", action="store_true",
                        help="attempt the 5000 certificate with only three steps")
    if parser.parse_args().control:
        value = main_total(3)
        if value >= 1:
            raise SystemExit(f"FAIL: J=3 at 5000 would require {value} < 1.")
    else:
        verify()
