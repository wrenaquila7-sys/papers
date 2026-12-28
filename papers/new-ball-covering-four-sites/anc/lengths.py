"""Propose integer multipliers for the length inequalities.

The caller checks every successful proposal from scratch, both the cost
bound on the whole interval and the determinant inequality. A failed
proposal never removes a branch.
"""
from math import gcd

SCALE = 1 << 32
TOTAL = 200000


def tangent(k):
    a, b, c = 4*(k-1), k*(k-1), 4*k*k
    g = gcd(a, b, c)
    return a//g, b//g, c//g


TANGENTS = tuple(tangent(k) for k in (2, 3, 4, 6, 9, 12))


def propose(labels, seam, two):
    # A rule (j,a,b,c) means a |p_j|^2 + b h^2 <= c.
    # labels gives (bit, i, j, x, y) for each edge in order.
    # The first rule has zero horizontal coefficient, so its index
    # is immaterial in both the weight and slope calculations.
    rules = [(-1, 0, 1, 4)]
    for k, (edge, *_) in enumerate(labels):
        if edge & seam:
            rules.extend((k, a, b, c) for a, b, c in TANGENTS)
        elif edge & two:
            rules.append((k, 4, 1, 16))
        else:
            rules.append((k, 1, 0, 4))
    mult = [TOTAL//(len(rules)*c) for j, a, b, c in rules]
    for _ in range(80):
        weights = [0]*len(labels)
        cost = beta = 0
        for z, (k, a, b, c) in zip(mult, rules):
            cost += c*z
            beta += b*z
            weights[k] += a*z
        if beta <= 0 or cost > 1 << 18:
            return

        # G has blocks L,B,B^t,P. Pin site 3. The unused rows of B
        # below let us evaluate differences involving the pinned site.
        L = [[0]*4 for i in range(4)]
        X, Y = [0]*4, [0]*4
        xx = xy = yy = 0
        for w, (edge, i, j, x, y) in zip(weights, labels):
            L[i][i] += w
            L[j][j] += w
            L[i][j] -= w
            wx, wy = w*x, w*y
            X[i] -= wx
            X[j] += wx
            Y[i] -= wy
            Y[j] += wy
            xx += wx*x
            xy += wx*y
            yy += wy*y
        # Only the upper triangle of L is stored. J is its adjugate
        # on sites 0, 1, 2 extended by a zero row and column.
        a, d, e, _ = L[0]
        b, f = L[1][1:3]
        c = L[2][2]
        A, D, E = b*c-f*f, e*f-d*c, d*f-b*e
        F, H, I = a*c-e*e, d*e-a*f, a*b-d*d
        det = a*A + d*D + e*E
        if det <= 0:
            return
        J = ((A, D, E, 0), (D, F, H, 0), (E, H, I, 0), (0, 0, 0, 0))
        U = [s*X[0]+t*X[1]+u*X[2] for s, t, u, v in J]
        V = [s*Y[0]+t*Y[1]+u*Y[2] for s, t, u, v in J]
        # [[p,q],[q,r]] is det(L) times the Schur complement.
        p = det*xx - sum(x*u for x, u in zip(X, U))
        q = det*xy - sum(x*v for x, v in zip(X, V))
        r = det*yy - sum(y*v for y, v in zip(Y, V))
        delta = p*r-q*q
        if delta <= 0:
            return
        if 27*16384*beta*delta > 125*cost**3*det**2:
            return weights, beta, cost

        # Rank-one logarithmic derivatives for G and L, rounded down
        # separately at SCALE. The derivative for beta is 1/beta.
        slope = []
        for edge, i, j, x, y in labels:
            u, v = det*x+U[i]-U[j], det*y+V[i]-V[j]
            z = J[i][i]+J[j][j]-2*J[i][j]
            t = r*u*u-2*q*u*v+p*v*v
            slope.append(SCALE*(t+z*delta)//(det*delta)-SCALE*z//det)
        gain = SCALE//beta
        new = []
        for z, (k, a, b, c) in zip(mult, rules):
            num = TOTAL*z*(a*slope[k]+b*gain)
            div = 3*c*SCALE
            new.append((num+div//2)//div)
        if min(new) < 0 or max(new) > TOTAL or new == mult:
            return
        mult = new
