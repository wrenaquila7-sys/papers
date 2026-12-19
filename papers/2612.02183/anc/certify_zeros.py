"""Arb certificate for the zeros of the Dickman transform F in Re s >= -5/2.

The integration uses real Gauss-Legendre nodes. Analytic
error estimates, the completion of the contour, and the proof of the
half-plane exclusion are given in Appendix A of the accompanying paper.
The input to the local Newton iteration is the integer pair (-2, 6).
"""

import math
import resource

import flint
from flint import acb, arb, ctx


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def box(error):
    radius = arb(0, error.upper())
    return acb(radius, radius)


class Transform:
    def __init__(self, cutoff, degree, order):
        self.nodes = []
        gauss = [arb.legendre_p_root(order, k, weight=True) for k in range(order)]
        rule = [((1 + root) / 2, weight / 8) for root, weight in gauss]
        previous_polynomials = []
        rho_at_left = arb(1)
        h = arb(1) / 4
        rho_remainder = arb(0, arb(2) ** (1 - degree))

        for cell in range(4 * cutoff):
            a = h * cell
            if cell < 4:
                coefficients = [arb(1)] + [arb(0)] * degree
            else:
                delayed = previous_polynomials[cell - 4]
                coefficients = [rho_at_left]
                for k in range(degree):
                    numerator = -h * (delayed[k] + k * coefficients[k])
                    coefficients.append(numerator / (a * (k + 1)))
            # At a real argument in [0,1], the omitted terms have absolute
            # sum <= 2 * 2^-degree by Cauchy on the radius-2 disc.
            polynomial = flint.arb_poly(coefficients)
            for t, w in rule:
                u = a + h * t
                density = polynomial(t) + rho_remainder
                self.nodes.append(((u + 2).log(), w * density / (u + 1)))
            rho_at_left = polynomial(1) + rho_remainder
            previous_polynomials.append(coefficients)

        # These bounds hold for F and its first derivative throughout the
        # rectangle, including complex phase growth in the quadrature proof.
        supremum = 4 * (cutoff + 3) ** 3 * arb(17).exp()
        quadrature_error = 4 * cutoff * supremum * arb(2) ** (-2 * order)
        tail = arb(2 * (cutoff + 4) ** 2) / math.factorial(cutoff)
        self.error = box(tail + quadrature_error)
        print(f"U={cutoff}, degree={degree}, Gauss order={order}, "
              f"tail <= {tail.upper()}, quadrature <= {quadrature_error.upper()}")

    def value(self, s, derivative=False):
        require(s.real >= arb("-2.5") and s.real <= 0 and abs(s.imag) <= 50,
                "quadrature parameter outside the certified rectangle")
        mass = acb(0)
        moment = acb(0)
        for log_base, weight in self.nodes:
            term = weight * ((-1 - s) * log_base).exp()
            mass += term
            if derivative:
                moment += term * log_base
        value = 1 - mass + self.error
        return (value, moment + self.error) if derivative else value


def outer_count(transform):
    # The top, bottom and right edges map to Re F > 0, so they can be
    # replaced together by the two straight edges joining their ends to 1.
    mesh = arb(1) / 8
    boundary = [transform.value(acb("-2.5", mesh * j)) for j in range(401)]
    require(boundary[-1].real > 0, "top endpoint")
    path = list(reversed(boundary)) + [v.conjugate() for v in boundary[1:]]
    curvature_error = 63 * mesh**2 / 8
    separation = arb(1)
    for a, b in zip(path, path[1:]):
        # Linear interpolation error <= max|F''| * mesh^2 / 8.
        hull = acb(a.real.union(b.real), a.imag.union(b.imag)) + box(curvature_error)
        lower = hull.abs_lower()
        require(lower > 0, "a full contour segment could meet zero")
        if lower < separation:
            separation = lower

    path.extend([acb(1), path[0]])
    total_angle = arb(0)
    for a, b in zip(path, path[1:]):
        angle = (b / a).arg()
        require(abs(angle) < arb.pi(), "branch of polygon angle ambiguous")
        total_angle += angle
    winding = total_angle / (2 * arb.pi())
    print(f"800 left-edge segments, certified lower distance {separation}")
    print(f"winding enclosure {winding}")
    require(winding > arb("2.5") and winding < arb("3.5"), "winding count")


def isolate(transform):
    center = acb(-2, 6)
    for _ in range(6):
        value, slope = transform.value(center, derivative=True)
        guess = center - value / slope
        # Fix an exact dyadic center after every predictor step.
        center = acb(guess.real.mid(), guess.imag.mid())
    radius = arb(10) ** -38
    require(center.real - radius > -2 and center.real + radius < -1,
            "root disc crosses a real-part boundary")
    require(center.imag - radius > 0 and center.imag + radius < 50,
            "root disc outside the upper rectangle")
    value, slope = transform.value(center, derivative=True)
    remainder = abs(value) + 63 * radius**2 / 2
    require(remainder < abs(slope) * radius, "local Rouche test failed")
    print(f"center {center}")
    print(f"disc radius {radius}, |F(center)| <= {abs(value).upper()}")
    print(f"|F'(center)| >= {abs(slope).lower()}")
    print(f"upper zero in {center + box(radius)}")
    root_slope = slope + box(63 * radius)
    print(f"F'(upper zero) in {root_slope}")
    print(f"residue -1/F'(upper zero) in {-1 / root_slope}")


def main():
    ctx.threads = 1
    limit = 3 * 1024**3
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    print(f"python-flint {flint.__version__}, threads {ctx.threads}")
    ctx.prec = 100
    outer_count(Transform(cutoff=14, degree=60, order=32))
    ctx.prec = 240
    precise = Transform(cutoff=48, degree=200, order=111)
    isolate(precise)
    value, slope = precise.value(acb(-1), derivative=True)
    require(0 in value and 1 in slope, "exact controls at -1")
    integral = 1 - precise.value(acb("-2.5"))
    v_bound = arb(2) ** arb("2.5") + arb("2.5") * integral.real
    print(f"V in {v_bound}")
    print(f"T0 in {v_bound + arb(2) ** arb('2.5')}")
    print("CERTIFIED: three zeros counting multiplicity, one in each of three disjoint sets.")


if __name__ == "__main__":
    main()
