"""ref3d.py -- independent reference for the per-triangle quantities, from explicit 3D vectors (mpmath, 50 digits).
Used only to TEST ivcore.geom (no proof relies on it).

Place the circumcircle around the north pole p, polar angle R; corner 0 at azimuth 0, corner 1 at azimuth psi_2, corner 2 at psi_2 + psi_0
(psi_k = 2 h_k is the arc cut off by side k, not containing corner k).  Then compute from the vectors:
  theta_k = arccos(u_{k+1} . u_{k+2});  alpha_k = angle between the tangent vectors at u_k;
  s_k = (v_T - M_e) . d_T with v_T = p / cos R, M_e = (u_i + u_j)/(1 + u_i.u_j), d_T the unit direction of the line
        {x : x.u_i = x.u_j = 1} pointing to u_k's side;  tau = (1/3) sum tan(theta_k/2) s_k.
"""
import mpmath as mp

mp.mp.dps = 50


def vec(R, phi):
    return mp.matrix([mp.sin(R) * mp.cos(phi), mp.sin(R) * mp.sin(phi), mp.cos(R)])


def dot(a, b):
    return sum(a[i] * b[i] for i in range(3))


def cross(a, b):
    return mp.matrix([a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]])


def norm(a):
    return mp.sqrt(dot(a, a))


def quantities(R, y0, y1):
    R = mp.mpf(R); y0 = mp.mpf(y0); y1 = mp.mpf(y1)
    y2 = 1 - y0 - y1
    psi = [2 * mp.pi * y0, 2 * mp.pi * y1, 2 * mp.pi * y2]
    phis = [mp.mpf(0), psi[2], psi[2] + psi[0]]
    u = [vec(R, ph) for ph in phis]
    p = mp.matrix([0, 0, 1])
    vT = p / mp.cos(R)
    theta = []; s = []; alpha = []
    for k in range(3):
        i, j = (k + 1) % 3, (k + 2) % 3
        cth = dot(u[i], u[j])
        cth = max(min(cth, mp.mpf(1)), mp.mpf(-1))
        theta.append(mp.acos(cth))
        M = (u[i] + u[j]) / (1 + dot(u[i], u[j]))
        dvec = cross(u[i], u[j])
        nd = norm(dvec)
        if nd == 0:
            s.append(None)
        else:
            dvec = dvec / nd
            if dot(dvec, u[k]) < 0:
                dvec = -dvec
            s.append(dot(vT - M, dvec))
        # angle at corner k between the sides to i and j
        t1 = u[i] - dot(u[k], u[i]) * u[k]
        t2 = u[j] - dot(u[k], u[j]) * u[k]
        n1 = norm(t1); n2 = norm(t2)
        if n1 == 0 or n2 == 0:
            alpha.append(None)
        else:
            c = dot(t1, t2) / (n1 * n2)
            c = max(min(c, mp.mpf(1)), mp.mpf(-1))
            alpha.append(mp.acos(c))
    tau = sum(mp.tan(theta[k] / 2) * s[k] for k in range(3)) / 3 if all(x is not None for x in s) else None
    return {'theta': theta, 's': s, 'alpha': alpha, 'tau': tau}
