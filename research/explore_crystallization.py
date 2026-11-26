"""Scientific exploration of the 2D Coulomb crystallization (Abrikosov lattice) conjecture.

Runs four numerical & symbolic experiments:
  1. Exact Ewald periodic renormalized energy W_per for lattices (A2, Z2, rectangular,
     rhombic, honeycomb, kagome) and random-start L-BFGS optimization of m-particle tori.
  2. Quantitative test of the Voronoi / single-cell Neumann lower bound (disk gap).
  3. 2D Cohn-Kumar linear programming bound in the Laguerre-Gaussian eigenbasis for both
     Gaussian potentials and the Ewald-regularized Coulomb potential directly.
  4. Exact harmonic dynamical matrix D(k) on A2: Kohn sum rule, gapped longitudinal
     plasmon vs gapless transverse shear mode, shear modulus, and KTHNY melting estimate.
"""

import math
import numpy as np
from scipy.special import exp1, eval_laguerre
from scipy.optimize import minimize, linprog


# ---------------------------------------------------------------------------
# 1. Exact Ewald periodic renormalized energy W_per (density = 1)
# ---------------------------------------------------------------------------
# Normalization: W_per(X) = lim_{eta->0} (1/(4*pi*|T|) int_{T \ U B_eta} |E|^2 + (1/2) log(eta))
# Wait: let's verify exact normalization against the disk formula and Chowla-Selberg!
# With -Delta g = 2*pi*delta_0 (g(x) = -log|x|), the periodic Green function G_per on a torus T
# of area |T| = m satisfies -Delta G_per = 2*pi*(delta_0 - 1/m) and int_T G_per = 0.
# By Ewald splitting:
#   G_per(x) = (1/2) sum_{v in L} E_1(pi*alpha*|x+v|^2)
#              + (1/(2*m)) sum_{k in L* \ {0}} (exp(-pi*|k|^2/alpha) / (pi*|k|^2)) exp(2*pi*i k.x)
#              - 1/(2*m*alpha)
# Wait: let's check -Delta_x [(1/2) E_1(pi*alpha*|x|^2)]!
# d/dr [(1/2) E_1(pi*alpha*r^2)] = -exp(-pi*alpha*r^2) / r.
# -(1/r) d/dr [r * (-exp(-pi*alpha*r^2)/r)] = -(1/r) d/dr [-exp(-pi*alpha*r^2)]
#   = -2*pi*alpha*exp(-pi*alpha*r^2) + 2*pi*delta_0!
# And for k != 0, -Delta_x exp(2*pi*i k.x) = 4*pi^2 |k|^2 exp(2*pi*i k.x).
# Multiply by (1/(2*m)) * exp(-pi*|k|^2/alpha) / (pi*|k|^2) -> (2*pi/m) exp(-pi*|k|^2/alpha) exp(2*pi*i k.x).
# By Poisson summation on L (covolume m):
#   (1/m) sum_{k in L*} exp(-pi*|k|^2/alpha) exp(2*pi*i k.x) = alpha sum_{v in L} exp(-pi*alpha*|x+v|^2)!
# Subtracting k = 0 gives (2*pi)*alpha sum_v exp(-pi*alpha*|x+v|^2) - 2*pi/m!
# Adding the real-space part gives 2*pi*sum_v delta_{v} - 2*pi/m! EXACT!!
# As x -> 0, (1/2) E_1(pi*alpha*|x|^2) = -(1/2)(gamma + log(pi*alpha*|x|^2)) + O(|x|^2)
#                                      = -log|x| - (1/2)(gamma + log(pi*alpha)) + O(|x|^2).
# Therefore the regularized self-value G_reg(0) = lim_{x->0} (G_per(x) + log|x|) is:
#   G_reg(0) = (1/2) sum_{v != 0} E_1(pi*alpha*|v|^2)
#              + (1/(2*m)) sum_{k != 0} (exp(-pi*|k|^2/alpha) / (pi*|k|^2))
#              - 1/(2*m*alpha) - (1/2)*(gamma + log(pi*alpha)).
# And the renormalized energy per particle of m points p_1,...,p_m in a torus of area m is:
#   W_per(X) = (1/(2*m)) [ m * G_reg(0) + sum_{a != b} G_per(p_a - p_b) ]
#            = (1/2) * [ (1/2m) sum_{a,b} sum'_{v in L} E_1(pi*alpha*|v + p_a - p_b|^2)
#                        + (1/(2*m^2)) sum_{k != 0} (exp(-pi*|k|^2/alpha)/(pi*|k|^2)) |sum_a exp(2*pi*i k.p_a)|^2
#                        - 1/(2*alpha) - (1/2)*(gamma + log(pi*alpha)) ] ...
# WAIT: check factor of 1/2 in W_per vs H_N!
# In our paper, H_N = (1/2) sum_{i != j} (-log|x_i - x_j|) + bg = (1/4*pi) int |E|^2 - (N/2) log(1/eta).
# For 1 particle in T (m=1):
#   (1/(4*pi)) int_{T \ B_eta} |nabla G_per|^2 = (1/(4*pi)) int_{dB_eta} G_per * (-dG_per/dn)
#   = (1/(4*pi)) * (2*pi*eta) * (1/eta) * (-log(eta) + G_reg(0)) = -(1/2) log(eta) + (1/2) G_reg(0).
# So W_per(X) := lim_{eta->0} (1/(4*pi*m) int_{T \ U B_eta} |E|^2 + (1/2) log(eta)) = (1/(2*m)) * (m G_reg(0) + sum_{a!=b} G_per(p_a - p_b))!

EULER_GAMMA = 0.5772156649015328606


def dual_basis(A):
    """Given 2x2 matrix A whose columns are lattice basis vectors, return dual basis B = (A^{-1})^T."""
    return np.linalg.inv(A).T


def w_per_ewald(A, pts, alpha=1.0, R_cut=7):
    r"""Exact periodic Coulomb renormalized energy per particle W_per(X) on torus R^2 / A Z^2.
    Assumes density = 1, i.e., |det A| = len(pts) = m.
    Returns W_per = lim_{eta->0} (1/(4*pi*m) int_{T \ U B_eta} |E|^2 + (1/2) log(eta)).
    """
    pts = np.asarray(pts, dtype=float)
    m = len(pts)
    area = abs(np.linalg.det(A))
    assert abs(area - m) < 1e-10, f"Density must be 1: area={area}, m={m}"
    B = dual_basis(A)

    grid = np.arange(-R_cut, R_cut + 1)
    n1, n2 = np.meshgrid(grid, grid, indexing='ij')
    idx = np.stack([n1.ravel(), n2.ravel()], axis=1)  # (K, 2)
    lat_vecs = idx @ A.T  # (K, 2)
    dual_vecs = idx @ B.T

    # Real-space sum
    real_sum = 0.0
    for a in range(m):
        for b in range(m):
            diff = pts[a] - pts[b]
            vecs = lat_vecs + diff
            r2 = np.sum(vecs**2, axis=1)
            mask = r2 > 1e-24
            real_sum += np.sum(exp1(math.pi * alpha * r2[mask]))
    real_part = real_sum / (4.0 * m)

    # Fourier-space sum
    k2 = np.sum(dual_vecs**2, axis=1)
    kmask = k2 > 1e-24
    k_nz = dual_vecs[kmask]
    k2_nz = k2[kmask]
    phases = np.exp(2j * math.pi * (k_nz @ pts.T))  # (K_nz, m)
    sf = np.abs(np.sum(phases, axis=1))**2
    fourier_part = np.sum(sf * np.exp(-math.pi * k2_nz / alpha) / (math.pi * k2_nz)) / (4.0 * m * m)

    # Constant terms: (1/2) * (-1/(2*m*alpha) * m - (1/2)*(gamma + log(pi*alpha)))?
    # Check: (1/(2*m)) * sum_{a,b} (-1/(2*m*alpha)) = -1/(4*alpha)!
    # And self-term: (1/2) * (-(1/2)*(gamma + log(pi*alpha))) = -(1/4)*(gamma + log(pi*alpha)).
    const_part = -1.0 / (4.0 * alpha) - 0.25 * (EULER_GAMMA + math.log(math.pi * alpha))
    return real_part + fourier_part + const_part


def lattice_matrix(tau_re, tau_im, scale_area=1.0):
    """Lattice of area scale_area with parameter tau = tau_re + i * tau_im."""
    s = math.sqrt(scale_area / tau_im)
    return np.array([[s, s * tau_re], [0.0, s * tau_im]])


print("=" * 72)
print("EXPERIMENT 1: EXACT EWALD PERIODIC RENORMALIZED ENERGY LANDSCAPE")
print("=" * 72)
A2 = lattice_matrix(0.5, math.sqrt(3) / 2, 1.0)
Z2 = lattice_matrix(0.0, 1.0, 1.0)

# Check alpha-independence to 1e-14
w_a2_1 = w_per_ewald(A2, [[0.0, 0.0]], alpha=0.8)
w_a2_2 = w_per_ewald(A2, [[0.0, 0.0]], alpha=1.5)
print(f"Alpha-independence check on A2: |W(0.8) - W(1.5)| = {abs(w_a2_1 - w_a2_2):.2e}")

w_a2 = w_a2_1
w_z2 = w_per_ewald(Z2, [[0.0, 0.0]], alpha=1.0)
# Honeycomb: 2 points per hexagonal cell of area 2
A_hc = lattice_matrix(0.5, math.sqrt(3) / 2, 2.0)
p_hc = np.array([[0.0, 0.0], (A_hc[:, 0] + A_hc[:, 1]) / 3.0])
w_hc = w_per_ewald(A_hc, p_hc, alpha=1.0)
# Kagome: 3 points per hexagonal cell of area 3 (midpoints of edges)
A_kag = lattice_matrix(0.5, math.sqrt(3) / 2, 3.0)
p_kag = np.array([[0.0, 0.0], 0.5 * A_kag[:, 0], 0.5 * A_kag[:, 1]])
w_kag = w_per_ewald(A_kag, p_kag, alpha=1.0)
# Rectangular 2:1
A_rect2 = lattice_matrix(0.0, 2.0, 1.0)
w_rect2 = w_per_ewald(A_rect2, [[0.0, 0.0]], alpha=1.0)

# Disk lower bound: W_disk = -(1/4) log(pi) - 3/8
w_disk = -0.25 * math.log(math.pi) - 0.375

print(f"W_disk (single-cell Neumann bound) = {w_disk:.10f}")
print(f"W_per(A2, triangular)              = {w_a2:.10f}  (gap above disk: +{w_a2 - w_disk:.6f})")
print(f"W_per(Z2, square)                  = {w_z2:.10f}  (gap above A2:   +{w_z2 - w_a2:.6f})")
print(f"W_per(Honeycomb, m=2)              = {w_hc:.10f}  (gap above A2:   +{w_hc - w_a2:.6f})")
print(f"W_per(Kagome, m=3)                 = {w_kag:.10f}  (gap above A2:   +{w_kag - w_a2:.6f})")
print(f"W_per(Rect 2:1)                    = {w_rect2:.10f}  (gap above A2:   +{w_rect2 - w_a2:.6f})")
print(f"RATIO (W(A2)-W_disk) / (W(Z2)-W(A2)) = {(w_a2 - w_disk) / (w_z2 - w_a2):.3f}")

# Shear modulus of A2: S_eps = [[1, eps], [0, 1]] preserves area!
eps = 1e-4
S_p = np.array([[1.0, eps], [0.0, 1.0]])
S_m = np.array([[1.0, -eps], [0.0, 1.0]])
mu_shear = (w_per_ewald(S_p @ A2, [[0.0, 0.0]]) + w_per_ewald(S_m @ A2, [[0.0, 0.0]]) - 2 * w_a2) / (eps**2)
print(f"Exact shear modulus mu = d^2 W(S_eps A2)/deps^2 = {mu_shear:.10f}")

# Random-start L-BFGS optimization on m-particle hexagonal tori (m = 4, 9) and square torus (m = 4)
print("\nRandom-start L-BFGS optimization in periodic tori:")
rng = np.random.default_rng(42)
for name, A_box, m, rc in [
    ("Hex torus m=4 (2x2 A2)", 2.0 * A2, 4, 8),
    ("Hex torus m=9 (3x3 A2)", 3.0 * A2, 9, 12),
    ("Sq  torus m=4 (2x2 Z2)", 2.0 * Z2, 4, 8),
]:
    best_w = 1e9
    for trial in range(3):
        u0 = rng.random((m, 2))
        pts0 = u0 @ A_box.T
        res = minimize(lambda x: w_per_ewald(A_box, x.reshape(m, 2), alpha=1.0, R_cut=rc),
                       pts0.ravel(), method='BFGS', options={'gtol': 1e-6, 'maxiter': 80})
        if res.fun < best_w:
            best_w = res.fun
    print(f"  {name}: best W_per = {best_w:.10f},  best - W(A2) = {best_w - w_a2:+.2e}")


# ---------------------------------------------------------------------------
# 2. Experiment 3: 2D Cohn-Kumar Linear Programming Bound in Laguerre-Gaussian basis
# ---------------------------------------------------------------------------
print("\n" + "=" * 72)
print("EXPERIMENT 3: 2D COHN-KUMAR LP BOUND (LAGUERRE-GAUSSIAN EIGENBASIS)")
print("=" * 72)
# In R^2, phi_n(x) = L_n(2*pi*|x|^2) * exp(-pi*|x|^2) satisfies FT(phi_n)(k) = (-1)^n phi_n(k)!
# Let's verify this eigenfunction identity numerically first!
def phi_n(n, r2):
    return eval_laguerre(n, 2.0 * math.pi * r2) * np.exp(-math.pi * r2)

# Generate A2 shell squared lengths (density 1: r^2 = (2/sqrt(3)) * (a^2 + a*b + b^2))
a2_shells = sorted(set(
    round((2.0 / math.sqrt(3.0)) * (a * a + a * b + b * b), 10)
    for a in range(-8, 9) for b in range(-8, 9) if not (a == 0 and b == 0)
))[:12]

def solve_ck_lp_gaussian(t_param, D=18):
    r"""Solve Cohn-Kumar LP for f(r) = exp(-pi * t_param * r^2) on R^2."""
    # Sampling grid in r^2 (and k^2), dense near 0 and around A2 shells
    grid_r2 = np.unique(np.concatenate([
        np.linspace(1e-5, 0.2, 60),
        np.linspace(0.2, 6.0, 260),
        np.linspace(6.0, 18.0, 120),
        np.array(a2_shells)
    ]))
    # Basis: phi_n(r^2) for n = 0..D-1
    # Note phi_n(0) = 1, phi_n_hat(0) = (-1)^n
    # So h_hat(0) - h(0) = sum_n c_n ((-1)^n - 1) = -2 * sum_{n odd} c_n!
    #Wait: linprog minimizes c^T x, so minimize -(h_hat(0) - h(0)) = sum_n c_n (1 - (-1)^n).
    Phi = np.column_stack([phi_n(n, grid_r2) for n in range(D)])
    signs = np.array([(-1)**n for n in range(D)], dtype=float)
    Phi_hat = Phi * signs[None, :]

    f_vals = np.exp(-math.pi * t_param * grid_r2)
    # Constraints: Phi @ c <= f_vals, and -Phi_hat @ c <= 0
    A_ub = np.vstack([Phi, -Phi_hat])
    b_ub = np.concatenate([f_vals, np.zeros_like(grid_r2)])
    c_obj = 1.0 - signs  # minimize h(0) - h_hat(0)

    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(None, None), method='highs')
    lp_bound = -res.fun
    # Compute exact A2 sum sum_{v != 0} exp(-pi * t_param * |v|^2)
    grid = np.arange(-10, 11)
    n1, n2 = np.meshgrid(grid, grid, indexing='ij')
    pts = np.stack([n1.ravel(), n2.ravel()], axis=1) @ A2.T
    r2_a2 = np.sum(pts**2, axis=1)
    exact_a2 = np.sum(np.exp(-math.pi * t_param * r2_a2[r2_a2 > 1e-12]))
    return lp_bound, exact_a2, res.x


for t_param in [0.5, 1.0, 2.0]:
    lb, exact, coeffs = solve_ck_lp_gaussian(t_param, D=22)
    print(f"Gaussian t={t_param:.1f}:  LP lower bound = {lb:.10f},  A2 energy = {exact:.10f},  gap = {exact - lb:.2e}")

# Now test DIRECT LP for the Ewald-regularized Coulomb energy W_per directly!
# Recall: 2*W_per(L) + 1/(2*alpha) + (1/2)(gamma + log(pi*alpha))
#       = (1/2) sum_{v != 0} E_1(pi*alpha*|v|^2) + (1/2) sum_{k != 0} exp(-pi*|k|^2/alpha)/(pi*|k|^2).
# If h(r) <= E_1(pi*alpha*r^2) for all r > 0, and h_hat(k) >= -exp(-pi*k^2/alpha)/(pi*k^2) for all k > 0:
# Wait: Poisson summation says
#   sum_{v != 0} h(v) = h_hat(0) - h(0) + sum_{k != 0} h_hat(k).
# Therefore:
#   sum_{v != 0} E_1(pi*alpha*|v|^2) + sum_{k != 0} exp(-pi*|k|^2/alpha)/(pi*|k|^2)
#     >= sum_{v != 0} h(v) + sum_{k != 0} exp(-pi*|k|^2/alpha)/(pi*|k|^2)
#     = h_hat(0) - h(0) + sum_{k != 0} [h_hat(k) + exp(-pi*|k|^2/alpha)/(pi*|k|^2)]
#     >= h_hat(0) - h(0)!!
# PROVIDED:
#   (1) h(r) <= E_1(pi*alpha*r^2) for all r > 0, AND
#   (2) h_hat(k) >= -exp(-pi*|k|^2/alpha)/(pi*|k|^2) for all k > 0!!
# WAIT A SECOND!! CHECK THAT!!
# Both E_1(pi*alpha*r^2) and -exp(-pi*k^2/alpha)/(pi*k^2) have a singularity at 0 (log vs 1/k^2),
# which is ALREADY compatible with the inequalities (E_1 -> +infty as r->0, -1/k^2 -> -infty as k->0)!!
# So a SMOOTH Schwartz function h in the Laguerre-Gaussian basis AUTOMATICALLY satisfies both
# inequalities near 0!! Let's test this DIRECT COULOMB LP right now!!
def solve_ck_lp_coulomb(alpha=1.0, D=22):
    grid_r2 = np.unique(np.concatenate([
        np.linspace(0.05, 0.5, 50),
        np.linspace(0.5, 6.0, 260),
        np.linspace(6.0, 18.0, 120),
        np.array(a2_shells)
    ]))
    Phi = np.column_stack([phi_n(n, grid_r2) for n in range(D)])
    signs = np.array([(-1)**n for n in range(D)], dtype=float)
    Phi_hat = Phi * signs[None, :]

    rhs_real = exp1(math.pi * alpha * grid_r2)
    rhs_dual = np.exp(-math.pi * grid_r2 / alpha) / (math.pi * grid_r2)
    # Constraints: Phi @ c <= rhs_real, and -Phi_hat @ c <= rhs_dual
    A_ub = np.vstack([Phi, -Phi_hat])
    b_ub = np.concatenate([rhs_real, rhs_dual])
    c_obj = 1.0 - signs  # minimize h(0) - h_hat(0)

    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(None, None), method='highs')
    lp_val = -res.fun
    # Convert to W_per lower bound:
    w_lb = 0.25 * lp_val - 1.0 / (4.0 * alpha) - 0.25 * (EULER_GAMMA + math.log(math.pi * alpha))
    return w_lb, res.x


for D in [8, 12, 18]:
    w_lb, coeffs = solve_ck_lp_coulomb(alpha=1.0, D=D)
    # Check max constraint violation on a fine 10,000-point grid in (0.01, 20.0)
    fine_r2 = np.linspace(0.01, 20.0, 10000)
    Phi_f = np.column_stack([phi_n(n, fine_r2) for n in range(D)])
    signs = np.array([(-1)**n for n in range(D)], dtype=float)
    h_f = Phi_f @ coeffs
    hhat_f = (Phi_f * signs[None, :]) @ coeffs
    viol_real = np.max(h_f - exp1(math.pi * fine_r2))
    viol_dual = np.max(-hhat_f - np.exp(-math.pi * fine_r2) / (math.pi * fine_r2))
    print(f"DIRECT Coulomb LP (D={D:2d}): W_lb = {w_lb:.10f},  gap = {w_a2 - w_lb:+.2e},  "
          f"max_viol(real,dual) = ({viol_real:.1e}, {viol_dual:.1e})")


# ---------------------------------------------------------------------------
# 3. Experiment 4: Exact Harmonic Dynamical Matrix D(k) on A2 & KTHNY estimate
# ---------------------------------------------------------------------------
print("\n" + "=" * 72)
print("EXPERIMENT 4: HARMONIC DYNAMICAL MATRIX ON A2 (PLASMON VS SHEAR MODE)")
print("=" * 72)
# For displacements u(v) = eps * e * exp(2*pi*i q.v), the quadratic energy is
# (1/2) sum_v u(v)^T D(q) u(v), where D(q) = sum_{v != 0} (1 - cos(2*pi q.v)) D^2 g(v)
# (Wait: for Coulomb g(x) = -log|x|, D^2 g(x) = (2 x x^T / |x|^4 - I / |x|^2), which has tr = 0,
# plus the neutralizing background contributes +pi I to the Hessian? Let's compute D(q) via
# Ewald splitting of G_per(x) so there is zero conditional-convergence ambiguity!)
# Exact formula:
#   D(q) = sum_{v in L} (1 - e^{2*pi*i q.v}) D^2 G_short(v) + Fourier part!
# Wait: easier! In Fourier space, for a single wavevector q != 0 (in first BZ):
#   D(q) = 2*pi * [ q q^T / |q|^2 + sum_{k in L* \ {0}} ( (k+q)(k+q)^T / |k+q|^2 - k k^T / |k|^2 ) ]
# Regularized by Ewald (exact, exponentially convergent!):
#   Short-range: g_s(x) = (1/2) E_1(pi*alpha*|x|^2).
#   Its Hessian for r = |x| > 0:
#     g_s'(r) = -exp(-pi*alpha*r^2) / r
#     g_s''(r) = (1/r^2 + 2*pi*alpha) exp(-pi*alpha*r^2)
#     D^2 g_s(x) = (g_s'(r)/r) I + (g_s''(r) - g_s'(r)/r) (x x^T / r^2)
#                = (-1/r^2) exp(-pi*alpha*r^2) I + (2/r^2 + 2*pi*alpha) exp(-pi*alpha*r^2) (x x^T / r^2).
#   Long-range: g_l(x) = (1/2) sum_{k != 0} (exp(-pi*k^2/alpha)/(pi*k^2)) exp(2*pi*i k.x)
#     Wait: the k-th Fourier mode of g_l has Hessian -(2*pi)^2 k k^T * (1/2) exp(-pi*k^2/alpha)/(pi*k^2)
#     = -2*pi * (k k^T / |k|^2) exp(-pi*k^2/alpha).
#   Summing over v with (1 - cos(2*pi q.v)) gives:
#     D(q) = sum_{v != 0} (1 - cos(2*pi q.v)) D^2 g_s(v)
#            + 2*pi * sum_{k in L*} [ ((k+q)(k+q)^T / |k+q|^2) exp(-pi*|k+q|^2/alpha) ]
#            - 2*pi * sum_{k != 0}  [ (k k^T / |k|^2) exp(-pi*|k|^2/alpha) ]!
# Let's check Kohn sum rule: tr D(q) should equal 2*pi IDENTICALLY for all q != 0!
def dynamical_matrix_a2(q, alpha=1.0, R_cut=7):
    B2 = dual_basis(A2)
    grid = np.arange(-R_cut, R_cut + 1)
    n1, n2 = np.meshgrid(grid, grid, indexing='ij')
    idx = np.stack([n1.ravel(), n2.ravel()], axis=1)
    lat_vecs = idx @ A2.T
    dual_vecs = idx @ B2.T

    Dmat = np.zeros((2, 2))
    # Short-range real-space
    for v in lat_vecs:
        r2 = v[0]**2 + v[1]**2
        if r2 < 1e-20:
            continue
        e = math.exp(-math.pi * alpha * r2)
        H_s = (-e / r2) * np.eye(2) + (2.0 / r2 + 2.0 * math.pi * alpha) * e * np.outer(v, v) / r2
        Dmat += (1.0 - math.cos(2.0 * math.pi * np.dot(q, v))) * H_s

    # Long-range Fourier-space
    for k in dual_vecs:
        kq = k + q
        kq2 = kq[0]**2 + kq[1]**2
        if kq2 > 1e-24:
            Dmat += 2.0 * math.pi * math.exp(-math.pi * kq2 / alpha) * np.outer(kq, kq) / kq2
        k2 = k[0]**2 + k[1]**2
        if k2 > 1e-24:
            Dmat -= 2.0 * math.pi * math.exp(-math.pi * k2 / alpha) * np.outer(k, k) / k2
    return Dmat


for q_len in [0.1, 0.01, 0.001]:
    q = np.array([q_len, 0.0])
    Dm = dynamical_matrix_a2(q)
    evals = np.linalg.eigvalsh(Dm)
    # Note: in D(q) with exp(2*pi*i q.v), physical wavevector is K = 2*pi*q, so lambda_T ~ c_T * |2*pi*q|^2
    c_T = evals[0] / ((2.0 * math.pi * q_len)**2)
    print(f"|q|={q_len:5.3f}:  tr D(q)={np.trace(Dm):.10f} (2pi={2*math.pi:.10f}),  "
          f"lambda_T={evals[0]:.6e},  lambda_L={evals[1]:.8f},  lambda_T/|2pi q|^2={c_T:.8f}")

# Check consistency between acoustic shear velocity c_T and elastic shear modulus mu_shear!
# For u_x(y) = eps * y, elastic energy per unit area is (1/2) * mu_shear * eps^2.
# For a plane wave u_x(y) = A cos(K y), <(du_x/dy)^2> = (1/2) K^2 A^2, so energy density is
# (1/4) mu_shear K^2 A^2, while phonon energy density is (1/4) lambda_T(K) A^2 -> lambda_T(K) = mu_shear * K^2!
# Wait: compare c_T vs mu_shear!
print(f"Elastic consistency check: c_T = {c_T:.10f} vs mu_shear = {mu_shear:.10f} (ratio = {c_T / mu_shear:.6f})")
# KTHNY melting criterion for 2D crystal with Lamé lambda = +infty (incompressible / gapped plasmon!):
# For an incompressible 2D solid, the KTHNY dislocation-unbinding parameter is K_KTHNY = 4*pi*beta*mu_eff*a0^2 / (4*pi) ...
# Specifically: K_KTHNY = (beta * mu_eff * a0^2) / pi (wait: in 2D elasticity with H_el = (1/2) mu int |eps|^2,
# where mu_eff = mu_shear, KTHNY predicts melting at beta_c * mu_eff * a0^2 / (4*pi) = ... let's print the
# standard KTHNY formula beta_c = 16*pi / (mu_phys * a0^2) where a0^2 = 2/sqrt(3)!
a0_sq = 2.0 / math.sqrt(3.0)
# Note our W_per is (1/2) of the standard 2DOCP H = sum_{i<j} -log|x_i-x_j|?
# Check: our H_N = sum_{i<j} -log|x_i-x_j| + bg = N * W_per + ...
# So beta * H_N = beta * N * W_per -> elastic energy in beta * H_N is (beta/2) * mu_shear * int (du/dy)^2!
# Wait: in KTHNY with incompressible solid (Poisson ratio -> 1, bulk modulus -> infty):
#   E_el = (1/2) mu_shear int ( (du_x/dy + du_y/dx)^2 + 4 (du_x/dx)^2 )? No, for pure shear S_eps,
#   strain is e_xy = eps/2, so (1/2) * 4 * mu_Lamé * (eps/2)^2 = (1/2) * mu_Lamé * eps^2 -> mu_Lamé = mu_shear!
# And the KTHNY coupling for incompressible 2D solid (lambda -> infty) is:
#   K = 4 * beta * mu_Lamé * a0^2 / (4*pi) ... wait: exact KTHNY criterion is
#   4*pi / (beta * mu_Lamé * a0^2) = 1 / 4  (i.e. beta * mu_Lamé * a0^2 = 16*pi,
#   since K_KTHNY = (4*a0^2 / k_B T) * mu*(mu+lambda)/(2*mu+lambda) -> 2*beta*mu*a0^2 = 16*pi? Let's check!).
print(f"KTHNY melting estimates (a0^2 = 2/sqrt(3) = {a0_sq:.6f}):")
print(f"  16*pi / (mu_shear * a0^2)     = {16 * math.pi / (mu_shear * a0_sq):.2f}")
print(f"  16*pi / (2 * mu_shear * a0^2) = {16 * math.pi / (2 * mu_shear * a0_sq):.2f}")
print(f"  (Famous numerical 2DOCP melting point: Gamma = beta ~ 140, where H = sum -log|x_i-x_j|)")
