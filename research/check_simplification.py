"""Symbolic checks for the infinitesimal localized-translation calculation.

Run from the repository root with python3 research/check_simplification.py.
These check algebra, not the probabilistic estimates in the research note.
"""

import sympy as s

r, theta = s.symbols('r theta', positive=True, real=True)
h = s.Function('h')(r)
hp, hpp = s.diff(h, r), s.diff(h, r, 2)
wr = h * s.cos(theta)
wt = -(h + r * hp) * s.sin(theta)


def zero(name, expression):
    assert s.simplify(s.trigsimp(s.expand_trig(expression))) == 0, name
    print('PASS:', name)


def divergence(vr, vt):
    return s.diff(r * vr, r) / r + s.diff(vt, theta) / r


ar = wr * s.diff(wr, r) + wt * s.diff(wr, theta) / r - wt**2 / r
at = wr * s.diff(wt, r) + wt * s.diff(wt, theta) / r + wr * wt / r
ar_formula = -r * hp**2 / 2 + (h * hp + r * hp**2 / 2) * s.cos(2 * theta)
at_formula = (-h * hp - r * h * hpp + r * hp**2) * s.sin(2 * theta) / 2
qr = -r * hp**2 / 2
qt = r * (3 * hp**2 + r * hp * hpp) * s.sin(2 * theta) / 2
f = -(hp**2 + r * hp * hpp) + (3 * hp**2 + r * hp * hpp) * s.cos(2 * theta)

zero('incompressibility', divergence(wr, wt))
zero('radial acceleration', ar - ar_formula)
zero('angular acceleration', at - at_formula)
zero('acceleration divergence', divergence(ar_formula, at_formula) - f)
zero('correction divergence', divergence(qr, qt) - f)
stream = (r * h * hp / 2 + r**2 * hp**2 / 4) * s.sin(2 * theta)
zero('solenoidal radial component', ar_formula - qr - s.diff(stream, theta) / r)
zero('solenoidal angular component', at_formula - qt + s.diff(stream, r))
flux = s.integrate(r * ar_formula, (theta, 0, 2 * s.pi))
zero('flux cancellation', flux + s.pi * r**2 * hp**2)
gradient_sq = (s.diff(wr, r)**2 + s.diff(wt, r)**2
               + ((s.diff(wr, theta) - wt) / r)**2
               + ((s.diff(wt, theta) + wr) / r)**2)
angular_energy = s.integrate(s.expand_trig(gradient_sq), (theta, 0, 2 * s.pi))
zero('Dirichlet energy density', angular_energy - s.pi * (3 * hp**2 + (2 * hp + r * hpp)**2))

# Independent one-dimensional Gaussian check of the sign in L^2 p / p.
x, beta = s.symbols('x beta', real=True, positive=True)
density = s.exp(-beta * x**2 / 2)
zero('second density derivative sign', s.diff(density, x, 2) / density - (beta**2 * x**2 - beta))

# Independent arbitrary polynomial data on all four sides test the signs
# and constant divergence of the rectangular field used in continuum filling.
y, u = s.symbols('y u', real=True)
width, height = s.symbols('width height', positive=True)
coeffs = s.symbols('c:12', real=True)
fl = coeffs[0] + coeffs[1]*y + coeffs[2]*y**2
fr = coeffs[3] + coeffs[4]*y + coeffs[5]*y**2
fb = coeffs[6] + coeffs[7]*x + coeffs[8]*x**2
ft = coeffs[9] + coeffs[10]*x + coeffs[11]*x**2
aa, bb = (fl+fr)/width, (fb+ft)/height
aa_mean = s.integrate(aa, (y, 0, height))/height
bb_mean = s.integrate(bb, (x, 0, width))/width
g1 = -(1-x/width)*fl + (x/width)*fr + s.integrate(bb_mean-bb.subs(x, u), (u, 0, x))
g2 = -(1-y/height)*fb + (y/height)*ft + s.integrate(aa_mean-aa.subs(y, u), (u, 0, y))
zero('rectangular left normal data', -g1.subs(x, 0)-fl)
zero('rectangular right normal data', g1.subs(x, width)-fr)
zero('rectangular bottom normal data', -g2.subs(y, 0)-fb)
zero('rectangular top normal data', g2.subs(y, height)-ft)
zero('rectangular constant divergence', s.diff(g1, x)+s.diff(g2, y)-aa_mean-bb_mean)

t = s.symbols('t', real=True)
angular_strain = s.integrate(s.exp(2*t)*s.cos(theta)**2
                            + s.exp(-2*t)*s.sin(theta)**2, (theta, 0, 2*s.pi))
zero('Piola angular singular energy', s.expand(angular_strain-2*s.pi*s.cosh(2*t)).rewrite(s.exp))
zero('Piola quadratic divergent coefficient', s.diff(angular_strain, t, 2).subs(t, 0)/2-4*s.pi)

# A general two-variable cutoff, with no radial assumption. This verifies
# the new stream-function splitting before specializing to the log cutoff.
cutoff = s.Function('cutoff')(x, y)


def rotated_gradient(expression):
    return s.Matrix([s.diff(expression, y), -s.diff(expression, x)])


xi = rotated_gradient(cutoff)
velocity = rotated_gradient(y*cutoff)
acceleration = velocity.jacobian([x, y])*velocity
solenoidal = rotated_gradient(y*cutoff*s.diff(cutoff, x))
quadratic_correction = y**2*xi.jacobian([x, y])*xi - 2*y*s.diff(cutoff, x)*xi
for component in range(2):
    zero(f'Cartesian acceleration splitting, component {component}',
         acceleration[component]-solenoidal[component]-quadratic_correction[component])
zero('Cartesian remainder is solenoidal',
     s.diff(solenoidal[0], x)+s.diff(solenoidal[1], y))

# Check against the earlier, independently computed polar acceleration.
qr_new = -r*hp**2*s.sin(theta)**2
qt_new = r*hp**2*s.sin(2*theta)
stream_new = r*h*hp*s.sin(2*theta)/2
zero('new radial correction agrees with polar acceleration',
     ar_formula-qr_new-s.diff(stream_new, theta)/r)
zero('new angular correction agrees with polar acceleration',
     at_formula-qt_new+s.diff(stream_new, r))
