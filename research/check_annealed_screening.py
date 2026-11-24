"""Finite checks of the algebra used in the averaged screening proof.

These verify the random-cell identities, the additive defect, and
the sign of the hybrid-energy conversion. They do not verify the PDE
estimates or the scale-uniform probabilistic bounds.
"""

from itertools import product, permutations
from math import exp, factorial, hypot, isclose, log


def close(left, right):
    assert isclose(left, right, rel_tol=1e-12, abs_tol=1e-12), (left, right)


# A bounded regularization makes the finite quadrature diagonal meaningful.
points = [(0., 0.), (.3, .1), (1.2, .2), (1.6, -.2), (2.6, .3), (3., -.1)]
cells = [[0, 1], [2, 3], [4, 5]]
rho = [.2, .8, .65, .35, .4, .6]
n = len(cells)


def kernel(i, j):
    x, y = points[i], points[j]
    return -.5 * log((x[0] - y[0])**2 + (x[1] - y[1])**2 + .07**2)


def external(i):
    x, y = points[i]
    return .4 * x*x + .2 * y - log(hypot(x + 2, y - 1))


def energy(config):
    return sum(kernel(config[i], config[j]) for i in range(n) for j in range(i)) + sum(external(i) for i in config)


q = {}
for draw in product(*cells):
    weight = 1.
    for i in draw:
        weight *= rho[i]
    for config in permutations(draw):
        q[config] = weight / factorial(n)
close(sum(q.values()), 1.)
mean_energy = sum(prob * energy(config) for config, prob in q.items())
continuum = .5 * sum(rho[i] * rho[j] * kernel(i, j) for i in range(6) for j in range(6)) + sum(rho[i] * external(i) for i in range(6))
self_cells = .5 * sum(rho[i] * rho[j] * kernel(i, j) for cell in cells for i in cell for j in cell)
close(mean_energy, continuum - self_cells)
entropy = sum(prob * log(prob) for prob in q.values())
close(entropy, sum(value * log(value) for value in rho) - log(factorial(n)))
print("PASS: random-cell expected energy and labelled entropy")

# Endpoint charges make pairs crossing a boundary additive.
weights = [1.] * len(points)
pair_cost = {}
for i in range(len(points)):
    for j in range(i):
        d = hypot(points[i][0] - points[j][0], points[i][1] - points[j][1])
        if d < 2:
            value = 1 + max(log(1/d), 0)
            pair_cost[j, i] = value
            weights[i] += value / 2
            weights[j] += value / 2
left = {i for i, xy in enumerate(points) if xy[0] < 1}
right = set(range(len(points))) - left
close(sum(weights[i] for i in left) + sum(weights[i] for i in right), sum(weights))
expanded = {i for i, xy in enumerate(points) if -2 < xy[0] < 3}
defect = len(expanded) + sum(v for (i, j), v in pair_cost.items() if i in expanded and j in expanded)
assert sum(weights[i] for i in left) <= defect <= sum(weights[i] for i in expanded)
print("PASS: endpoint additivity and defect sandwich, including crossing pairs")

# Energies below are already divided by 4*pi. The removed old circles
# carry +n*log(1/eta)/2 in the point-to-continuum conversion.
old_point = 7.3
hybrid_point = 2.1
inside_n, outside_n = 3, 4
ell = log(100)
inside_defect, outside_defect = .9, .4
inside_background, outside_background = .03, .07
old_smeared = old_point - inside_defect - outside_defect + (inside_n + outside_n) * ell/2 + inside_background + outside_background
hybrid_smeared = hybrid_point - outside_defect + outside_n * ell/2 + outside_background
close(hybrid_point - old_point,
      hybrid_smeared - old_smeared + inside_n * ell/2 - inside_defect + inside_background)
assert hybrid_point - old_point <= hybrid_smeared - old_smeared + inside_n * ell/2 + inside_background
print("PASS: hybrid energy self-term and background signs")

beta = 1.3
assert sum(prob * exp(-beta * energy(config)) for config, prob in q.items()) >= exp(-beta * mean_energy)
print("PASS: Jensen has the required direction for the Gibbs comparison")

# Exact quadrature for the global cell construction. The original density
# patches have noninteger masses; the sampling cells may cross their edges.
# Fractions make mass, coverage, and positivity checks exact.
from fractions import Fraction as Fr


def check_global_cells(scale, raw_density):
    xs = [Fr(0), Fr(7, 3)*scale, Fr(11, 2)*scale, Fr(8)*scale]
    ys = [Fr(0), Fr(5, 4)*scale, Fr(19, 4)*scale, Fr(8)*scale]
    side = xs[-1]
    total = sum(raw_density[j][i] * (xs[i+1]-xs[i]) * (ys[j+1]-ys[j])
                for j in range(3) for i in range(3))
    target = int(side**2)
    density = [[Fr(v)*target/total for v in row] for row in raw_density]
    low = min(map(min, density))
    high = max(map(max, density))

    def overlap(a, b, c, d):
        return max(Fr(0), min(b, d)-max(a, c))

    def mass(x0, x1, y0, y1):
        return sum(density[j][i] * overlap(x0, x1, xs[i], xs[i+1])
                   * overlap(y0, y1, ys[j], ys[j+1])
                   for j in range(3) for i in range(3))

    def inverse_mass(knots, weights, target_mass):
        # weights are mass per unit length on successive intervals.
        remaining = Fr(target_mass)
        for a, b, weight in zip(knots, knots[1:], weights):
            capacity = (b-a)*weight
            if remaining <= capacity:
                return a+remaining/weight
            remaining -= capacity
        raise AssertionError('target exceeds total mass')

    row_count = int(side)
    small, extra = divmod(target, row_count)
    row_masses = [small+(j < extra) for j in range(row_count)]
    horizontal_weights = [sum(density[j][i]*(xs[i+1]-xs[i]) for i in range(3))
                          for j in range(3)]
    bottom, cumulative = Fr(0), 0
    cells_out = []
    for row_mass in row_masses:
        cumulative += row_mass
        top = inverse_mass(ys, horizontal_weights, cumulative)
        height = top-bottom
        assert Fr(row_mass)/(high*side) <= height <= Fr(row_mass)/(low*side)
        vertical_weights = [sum(density[j][i]*overlap(bottom, top, ys[j], ys[j+1])
                                for j in range(3)) for i in range(3)]
        left = Fr(0)
        for cut in range(1, row_mass+1):
            right = inverse_mass(xs, vertical_weights, cut)
            assert mass(left, right, bottom, top) == 1
            assert 1/(high*height) <= right-left <= 1/(low*height)
            cells_out.append((left, right, bottom, top))
            left = right
        assert left == side
        bottom = top
    assert bottom == side
    assert len(cells_out) == target
    assert sum((x1-x0)*(y1-y0) for x0, x1, y0, y1 in cells_out) == side**2
    patch_masses = [mass(xs[i], xs[i+1], ys[j], ys[j+1])
                    for j in range(3) for i in range(3)]
    assert any(v.denominator != 1 for v in patch_masses)
    assert any(x0 < edge < x1 for x0, x1, _, _ in cells_out for edge in xs[1:-1])


for scale in (1, 3):
    for raw_density in (
        [[Fr(1)]*3 for _ in range(3)],
        [[Fr(1, 2), Fr(5, 4), Fr(3, 2)],
         [Fr(7, 4), Fr(2, 3), Fr(5, 6)],
         [Fr(4, 3), Fr(3, 4), Fr(9, 8)]],
    ):
        check_global_cells(scale, raw_density)
print("PASS: exact global mass-one cells across noninteger-mass density patches")

# Weighted adjoint identity for state-dependent displacement. The law below
# is correlated, and the displacement kernel is deliberately asymmetric.
# Exact fractions check that summing all choices of moved labels really
# produces the claimed product, including empty and full moved regions.
group_size, particle_number = 7, 3
configs = list(product(range(group_size), repeat=particle_number))
weights = {c: Fr(1+sum(c)**2+7*(c[0] == c[2])) for c in configs}
normalization = sum(weights.values())
probabilities = {c: value/normalization for c, value in weights.items()}
displacements = [(0, Fr(1, 3)), (1, Fr(2, 3))]
multiplier = 3

for region in (set(), {0}, {0, 2}, set(range(group_size))):
    arrivals = [sum(prob for origin in region for shift, prob in displacements
                    if (origin+shift) % group_size == destination)
                for destination in range(group_size)]
    assert all(0 <= value <= 1 for value in arrivals)
    factors = [int(destination not in region)+multiplier*arrivals[destination]
               for destination in range(group_size)]
    expanded_region = region | {j for j, value in enumerate(arrivals) if value}
    assert all(factors[j] == 1 for j in range(group_size) if j not in expanded_region)
    assert all(factors[j] <= 1+multiplier for j in expanded_region)
    forward_integral = Fr(0)
    for config in configs:
        transitions = [[((value+shift) % group_size, prob)
                        for shift, prob in displacements] if value in region
                       else [(value, Fr(1))] for value in config]
        averaged_density = Fr(0)
        for output in product(*transitions):
            destination = tuple(value for value, _ in output)
            transition_weight = Fr(1)
            for _, prob in output:
                transition_weight *= prob
            averaged_density += transition_weight*probabilities[destination]
        forward_integral += multiplier**sum(value in region for value in config)*averaged_density
    reverse_integral = Fr(0)
    for config, prob in probabilities.items():
        factor = Fr(1)
        for value in config:
            factor *= factors[value]
        reverse_integral += prob*factor
    assert forward_integral == reverse_integral
print("PASS: weighted adjoint product identity under a correlated particle law")
