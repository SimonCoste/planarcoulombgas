"""Independent polar-quadrature checks of the exact stress in paper/GFF.tex.

Compare the force definition of A(v) with the truncated Maxwell stress and
segment corrections. A single charge sits at zero in a uniform background;
nonradial harmonic polynomials model the regular exterior field. The test
vector fields vanish to high order on the unit circle. This checks signs,
normalizations, and nonlinear test fields, not probabilistic limit arguments.
Requires NumPy and SymPy.
"""

import numpy as np
import sympy as sp
from numpy.polynomial.legendre import leggauss


def gauss(n, lo, hi):
    nodes, weights = leggauss(n)
    return lo + (hi - lo) * (nodes + 1) / 2, (hi - lo) * weights / 2


x, y = sp.symbols("x y", real=True)
radius = 0.25
theta = 2 * np.pi * np.arange(128) / 128
directions = np.stack((np.cos(theta), np.sin(theta)), axis=-1)


def evaluator(expressions, shape):
    functions = [sp.lambdify((x, y), e, "numpy") for e in expressions]

    def evaluate(points):
        xx, yy = points[..., 0], points[..., 1]
        values = [np.broadcast_to(f(xx, yy), xx.shape) for f in functions]
        return np.stack(values, axis=-1).reshape(xx.shape + shape)

    return evaluate


def disk_integral(function, lo=0.0, hi=1.0):
    radii, weights = gauss(80, lo, hi)
    points = radii[:, None, None] * directions[None, :, :]
    values = function(points)
    return np.einsum("r,rt->", weights * radii, values) * 2 * np.pi / len(theta)


for case in range(3):
    h = (
        sp.pi * (x * x + y * y) / 2
        + (case + 1) * x / 3 - y / 5
        + sp.Rational(2, 7) * (x * x - y * y)
        + (case - 1) * x * y / 4
        + sp.Rational(1, 9) * (x**3 - 3 * x * y**2)
    )
    cutoff = (1 - x * x - y * y) ** 6
    v_expr = [
        cutoff * (1 + x + (case + 1) * x * y + y * y / 2),
        cutoff * (-sp.Rational(1, 3) + y - x * x + case * x * y),
    ]
    regular = evaluator([sp.diff(h, x), sp.diff(h, y)], (2,))
    velocity = evaluator(v_expr, (2,))
    jacobian = evaluator([sp.diff(v, z) for v in v_expr for z in (x, y)], (2, 2))
    origin = np.zeros(2)

    def raw(points):
        return regular(points) - points / np.sum(points**2, axis=-1)[..., None]

    force = velocity(origin) @ regular(origin) - disk_integral(
        lambda p: np.einsum("...a,...a->...", velocity(p), raw(p))
    )

    def maxwell(points, truncated):
        field = regular(points) if truncated else raw(points)
        stress = np.einsum("...a,...b->...ab", field, field)
        stress -= np.sum(field**2, axis=-1)[..., None, None] * np.eye(2) / 2
        return np.einsum("...ab,...ab->...", jacobian(points), stress) / (2 * np.pi)

    continuous = disk_integral(lambda p: maxwell(p, True), 0, radius)
    continuous += disk_integral(lambda p: maxwell(p, False), radius, 1)

    boundary = radius * directions
    boundary_coefficient = directions / (2 * radius) - regular(boundary)
    direct_circle = np.mean(np.einsum(
        "ta,ta->t", velocity(boundary) - velocity(origin), boundary_coefficient
    ))
    direct_disk = disk_integral(
        lambda p: np.einsum("...a,...a->...", velocity(p) - velocity(origin),
                            p / np.sum(p**2, axis=-1)[..., None]),
        0, radius,
    )

    # Evaluate the tensor pairing through segment averages of Dv, independently
    # of the endpoint differences used in the force/circle formula.
    times, time_weights = gauss(16, 0, 1)

    def segment_derivative(points):
        nodes = times.reshape((-1,) + (1,) * points.ndim) * points[None, ...]
        return np.tensordot(time_weights, jacobian(nodes), axes=(0, 0))

    circle_tensor = np.einsum("ta,tb->tab", boundary_coefficient, boundary)
    segment_circle = np.mean(np.einsum(
        "tab,tab->t", segment_derivative(boundary), circle_tensor
    ))

    def segment_disk_value(points):
        tensor = np.einsum("...a,...b->...ab", points, points)
        tensor /= np.sum(points**2, axis=-1)[..., None, None]
        return np.einsum("...ab,...ab->...", segment_derivative(points), tensor)

    segment_disk = disk_integral(segment_disk_value, 0, radius)
    exact = continuous + segment_circle + segment_disk
    circle_formula = continuous + direct_circle + direct_disk
    trace_mass = np.trace(np.mean(circle_tensor, axis=0)) + np.pi * radius**2
    hessian = np.array(sp.hessian(h, (x, y)).subs({x: 0, y: 0})).astype(float)
    atom = np.eye(2) / 4 - radius**2 * (hessian - np.pi * np.eye(2)) / 2
    atomic_approximation = continuous + np.sum(jacobian(origin) * atom)

    assert abs(force - exact) < 1e-10, (case, force, exact)
    assert abs(force - circle_formula) < 1e-10
    assert abs(trace_mass - 0.5) < 1e-12
    assert abs(force - atomic_approximation) > 1e-4
    print(f"case {case}: force={force:.12g}, exact error={abs(force-exact):.2e}, "
          f"atomic error={abs(force-atomic_approximation):.2e}, trace={trace_mass:.12g}")

print("All exact-stress checks passed; analytic compactness and CLT are not tested.")
