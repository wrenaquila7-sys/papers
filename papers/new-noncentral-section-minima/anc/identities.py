"""Exact algebra checks for the three derivative arguments in main.tex.

The paper gives the factorizations. This file checks them using rational
functions and polynomial arithmetic. No samples or floating-point tests
are used. It is independent of switches.py.
"""
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")


def zero(expr):
    """Check an identity after clearing denominators."""
    assert sp.cancel(expr) == 0, expr


def symmetric():
    """Section 2. Verify the endpoint derivatives and contact polynomial."""
    x, k, w, h = sp.symbols("x k lambda h")
    n = sp.Symbol("n")
    beta = lambda j, a: sp.factorial(j) / sp.prod(a+i for i in range(1, j+2))
    weighted = lambda j, a: beta(j, a) - beta(j+2, a)
    zero(beta(0, n-1)/beta(2, n-1) - (n+1)*(n+2)/2)
    zero(weighted(1, n-2)/weighted(0, n-2) - (n+4)/(n+2)**2)
    zero(weighted(1, 0)/weighted(0, 0) - sp.Rational(3, 8))
    bprime = (beta(3, 0)/beta(2, 0) - beta(1, 0)/beta(0, 0))/2
    rprime = -(1-k)*(weighted(2, 0)/weighted(1, 0) - weighted(1, 0)/weighted(0, 0))
    zero(bprime + rprime - (19*k-4)/120)

    q = 1/(x+3)
    m = (1+(1+3*k)*w*q)/(2+(1+2*k)*w)
    rho0 = 1+(1+k)*w-(1+2*k)*w*m
    rho1 = (1-(1+2*k)*w*m)/(1-k*w)
    A = 2+(1+k)*x
    B = 12+6*x+(1+k)*x**2

    def D(y, value):
        return (2*(1+k*y)**2 - (1+2*k)*(1+3*k)*q*y**2
                - (2+(1+4*k)*y)*value)

    zero(rho0-2*m-w*A/(x+3))
    zero(D(w/(1-k*w), rho1))
    T = x*sp.sqrt(x+3)/(w*A)
    H = 8*(x+3)/((x+2)*B)
    dx = (x+3)*(2-(x+2)*h)
    zero(dx+(h*(1-q)-2*q)/q**2)
    zero((sp.diff(T, x)*dx+sp.diff(T, w)*w)/T-B*(x+2)*(H-h)/(2*x*A))
    zero(2-(x+2)*H-2*x*A/B)
    G = sp.cancel(1-H-sp.diff(H, x)/H*dx.subs(h, H))
    # Coefficients in increasing powers of x, as displayed in the paper.
    coeffs = [
        576*(19*k-4),
        576*(36*k**2+46*k-7),
        144*(60*k**3+332*k**2+213*k-16),
        24*(48*k**4+792*k**3+1970*k**2+881*k-9),
        12*(192*k**4+1372*k**3+2144*k**2+769*k+27),
        12*(136*k**4+586*k**3+669*k**2+208*k+13),
        (k+1)*(480*k**3+991*k**2+348*k+29),
        2*(k+1)**2*(5*k+1)**2,
    ]
    poly = sum(c*x**i for i, c in enumerate(coeffs))
    zero((x+2)**2*(x+3)*B**4*D(G, H) - x**2*A**2*poly)
    for i, coeff in enumerate(coeffs):
        c = sp.Poly(coeff, k)
        assert all(v > 0 for v in c.all_coeffs()[:-1])
        if i == 0:
            assert c.eval(sp.Rational(4, 19)) == 0
        elif i < 4:
            a, b = [(12, 15), (6, 8), (0, 1)][i-1]
            assert c.eval(sp.Rational(a, 100)) < 0 < c.eval(sp.Rational(b, 100))
        else:
            assert c.nth(0) > 0
    print("Symmetric: endpoints, derivative, polynomial and sign intervals verified.")


def general():
    """Section 3. Derive the two factorizations in the monotonicity lemma."""
    n, m, V, r, c = sp.symbols("n m V r c")
    R = (n+2)*V-1+m**2
    cot = (n-(n+2)*(V+m**2))/(2*m)
    zero((c**2-1-((n+1)*m+c)**2+n**2-(n+1)*R).subs(c, cot))
    Vdot = -2*m*R+2*(m*(cot**2-1)-cot*R)/(n+2)
    U = (1-m**2-3*V)/(2*m*sp.sqrt(V))
    D = -2*R*V*(1+m**2-3*V)-m*Vdot*(1-m**2+3*V)
    zero(4*m**2*V**sp.Rational(3, 2)*(sp.diff(U, m)*R+sp.diff(U, V)*Vdot)-D)
    B = (1+3*r)*(1-r)*(n*(1+r)+2*r)
    F = (1-3*r)*(n*(1+r)**2+2*r*(r-3))/B
    zero(D.subs(V, (1-m**2)*r)-(1-m**2)**2*B*(m**2-F)/2)
    Vzero = -2*R*V*(1+m**2-3*V)/(m*(1-m**2+3*V))
    rzero = Vzero/(1-m**2)+2*m*R*V/(1-m**2)**2
    zero((rzero/R).subs(V, (1-m**2)*r)-2*r*(3*r-1)/(m*(1+3*r)*(1-m**2)))
    sign = F*(1+3*r)*(1-F)+sp.diff(F, r)*r*(1-3*r)
    zero(sign-16*r**2*(n-1)*(1-3*r)*(n*(1+r)**2+3-2*r-13*r**2)/B**2)
    mc = (n-1)/(n+1)
    v = n/(n+2)
    Vc = 4*v/(n+1)**2
    zero((1-mc**2-3*Vc)/(2*mc)-2*v/(n+1))

    # Width, peak and simplex normalizations in Sections 3 to 5.
    a, b = sp.symbols("A B")
    m = a-b
    left, right = m-(n+1)*a, m+(n+1)*b
    constraint = a*a+b*b+2*a*b/n
    zero((a**3+b**3)*2*(n+1)/((n+2)*(a+b))-m*m-v*constraint)
    zero((n+1)*(a+b)**2-2*n*constraint+(n-1)*m**2)
    zero((n-1)*m+left+right)
    zero((n-1)*m*m+left**2+right**2-n*(n+1)*constraint)
    zero((1-(1-m)/((n+1)*b))*(n+1)/(n-1) - 1-(a+b-1)/((n-1)*b))
    zero((1+m/((n+1)*b))*(n+1)/n - 1-a/(n*b))
    print("General: derivative, first zero, cone and simplex identities verified.")


def central():
    """Check the identities in the restatement of Ambrus and Gargyan."""
    A, B, G, j, c0, c1 = sp.symbols("alpha beta gamma j c0 c1")
    # c0 and c1 stand for B_j and B_(j+1), including the final c1=0.
    ode = (j*(j-1)*c0 - j*(j+1)*c1 - (A-B-2)*j*c0
           + (A+G-2)*(j+1)*c1 - (A-1)*B*c0)
    zero(ode - ((j+1)*(A+G-2-j)*c1 - (B+j)*(A-1-j)*c0))
    zero(ode.subs({j: A-1, c1: 0}))

    # a, b and g in the polynomial ring stand for the multiplicities.
    _, a, b, g, x = sp.ring('a,b,g,x', sp.ZZ)
    m = b+g
    F = a*(a+m)+b*g*x**2
    U, V = a+g*x, a-b*x
    W, Z = m+U, m+V
    J = U*V*W*Z
    assert U*Z-V*W == m**2*x
    assert (U*Z).diff(x)*V*W-(V*W).diff(x)*U*Z == m**2*F
    H = ((a-1)*b*U*W*Z*F - b*g*x*J + b*g*U*V*Z*F
         - b*(a-1+g)*U*V*W*F)
    P = (2*b*g*(b-g)*x**3 - 3*b*g*(3*a+m)*x**2
         - 3*a*(a+m)*(b-g)*x + a*(a+m)*(a+2*m))
    # L and R have denominator m^2*x, N has denominator m^2*F^2.
    Lnum = (a-b-1)*U*Z-(a+g-1)*V*W
    Rnum = (a-1)*b*U*Z
    # Multiply the constant term of D' and CP by m^2*F^3*x*J.
    part1 = Lnum*H*F**2 + Rnum*m**2*F**4 - H**2*x
    part2 = (H.diff(x)*F-2*H*F.diff(x))*x*J
    assert part1-part2 == a*b*g*W*Z*P*x*J
    assert P.diff(x).diff(x) == 6*b*g*(2*(b-g)*x-3*a-m)

    xx = x.as_expr()
    sub = {a.as_expr(): A, b.as_expr(): B, g.as_expr(): G}
    N = (H.as_expr()/(m**2*F**2).as_expr()).subs(sub)
    mm = B+G
    UU, VV = A+G*xx, A-B*xx
    FF = A*(A+mm)+B*G*xx**2
    rho = mm**2*FF/(UU*VV*(mm+UU)*(mm+VV))
    prefactor_derivative = (-(A-1)*B/VV+B*G*xx/FF
                            - B*G/(mm+UU)+(A-1+G)*B/(mm+VV))
    zero(N+prefactor_derivative/rho)
    rho0 = mm**2/(A*(A+mm))
    zero(rho.subs(xx, 0)-rho0)
    M1 = B*(A-1)/mm
    Mprime = M1+(A-2)*(B+1)*M1/(mm+1)-M1**2
    zero(M1-N.subs(xx, 0))
    Dprime0 = rho0*Mprime-sp.diff(N, xx).subs(xx, 0)
    zero(Dprime0-B*G*(A+2*mm)/(A*mm**2*(mm+1)))
    assert Dprime0.subs({A: 2, B: 1, G: 1}) == sp.Rational(1, 4)

    # Differentiate first, then replace values at a joint zero.
    S, r, D, C, P, L = (sp.Function(f)(xx) for f in ("S", "rho", "D", "C", "P", "L"))
    Dxx, Px = sp.symbols("Dxx Px")
    third = sp.diff(S*r*D, xx, 2).xreplace({D: 0, sp.diff(D, xx): 0,
                                            sp.diff(D, xx, 2): Dxx})
    zero(third-S*r*Dxx)
    second = sp.diff(C*P+L*D-r*D**2, xx).xreplace(
        {D: 0, sp.diff(D, xx): 0, P: 0, sp.diff(P, xx): Px})
    zero(second-C*Px)
    zero(rho*A*B*G*(mm+UU)*(mm+VV)/(mm**2*FF**3) - A*B*G/(UU*VV*FF**2))
    print("Central input: recurrence, differential equation and chain rules verified.")


if __name__ == "__main__":
    symmetric()
    general()
    central()
