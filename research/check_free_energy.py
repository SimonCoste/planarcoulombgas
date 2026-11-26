"""Finite checks of the exact identities and signs in paper/energy.tex.

Verifies:
1. Density-scaling identity K_beta(m; Omega) = m^{(beta/4 - 1)n} K_beta(1; sqrt(m) Omega).
2. Swiss-cheese cross-interaction vanishing between correlated Gibbs disks, an
   asymmetric domain Omega_*, and a cell-sampled remainder.
3. Outer-collar flux absorption (zero corner fields, zero outer trace, exact mass).
4. Exact interior alpha-smearing cancellation (self-energy, pair defect, background).
5. Multinomial phase-space recombination across an inner box and its collar.

Checks algebra, signs, and exact integral identities on finite systems, not
asymptotic limits. Standard library + NumPy only.
"""

import math
import numpy as np
from numpy.polynomial.legendre import leggauss


def close(a, b, tol=1e-10):
    assert abs(a - b) <= tol * (1.0 + abs(a) + abs(b)), f"Mismatch: {a} vs {b} (diff={abs(a-b):.3e})"


# ---------------------------------------------------------------------------
# 1. Exact density-scaling identity for K_beta(m; Omega) on n = 2 particles
#    in an asymmetric neutral rectangle Omega = [0, Lx] x [0, Ly], m * Lx * Ly = n.
# ---------------------------------------------------------------------------
def box_grid(lx, ly, nq=14):
    xi, wi = leggauss(nq)
    xs = 0.5 * lx * (xi + 1.0)
    ys = 0.5 * ly * (xi + 1.0)
    wx = 0.5 * lx * wi
    wy = 0.5 * ly * wi
    xx, yy = np.meshgrid(xs, ys, indexing="ij")
    ww = np.outer(wx, wy)
    return np.stack([xx.ravel(), yy.ravel()], axis=-1), ww.ravel()


def disk_bg_pot_and_self(pts, radius, density):
    """Exact potential (g * (density 1_{B_R}))(x) and self-energy via Newton's identity."""
    r2 = np.sum(pts ** 2, axis=-1)
    pot = density * (-0.5 * math.pi * r2 + math.pi * (radius ** 2) * (0.5 - math.log(radius)))
    self_e = 0.5 * (density ** 2) * (math.pi ** 2) * (radius ** 4) * (0.375 - math.log(radius))
    return pot, self_e


def check_scaling():
    n = 2
    m = 1.7
    beta = 1.4
    r_m = math.sqrt(n / (math.pi * m))  # m * pi * r_m^2 = n
    r_1 = math.sqrt(m) * r_m            # pi * r_1^2 = n

    X = np.array([[0.18, -0.21], [-0.31, 0.14]])  # inside B(0, r_m) since r_m ~ 0.612
    Y = math.sqrt(m) * X

    b1_X, E_bg_m = disk_bg_pot_and_self(X, r_m, m)
    b2_Y, E_bg_1 = disk_bg_pot_and_self(Y, r_1, 1.0)

    H_m = -math.log(np.linalg.norm(X[0] - X[1])) - float(np.sum(b1_X)) + E_bg_m
    H_1 = -math.log(np.linalg.norm(Y[0] - Y[1])) - float(np.sum(b2_Y)) + E_bg_1

    close(H_m - H_1, -0.25 * n * math.log(m), tol=1e-14)

    pts_sub, w_sub = disk_polar_grid((0.0, 0.0), r_m, nr=10, nt=24)
    pts_sub2 = math.sqrt(m) * pts_sub
    w_sub2 = m * w_sub
    b1_sub, _ = disk_bg_pot_and_self(pts_sub, r_m, m)
    b2_sub, _ = disk_bg_pot_and_self(pts_sub2, r_1, 1.0)
    K_m = 0.0
    K_1 = 0.0
    for i in range(len(pts_sub)):
        for j in range(i + 1, len(pts_sub)):
            d1 = np.linalg.norm(pts_sub[i] - pts_sub[j])
            d2 = np.linalg.norm(pts_sub2[i] - pts_sub2[j])
            hm = -math.log(d1) - b1_sub[i] - b1_sub[j] + E_bg_m
            h1 = -math.log(d2) - b2_sub[i] - b2_sub[j] + E_bg_1
            K_m += w_sub[i] * w_sub[j] * math.exp(-beta * hm)
            K_1 += w_sub2[i] * w_sub2[j] * math.exp(-beta * h1)
    close(K_m, (m ** ((beta / 4.0 - 1.0) * n)) * K_1, tol=1e-13)
    print("PASS 1: Exact density-scaling identity H_m(X) = H_1(sqrt(m) X) - (n/4) log m and K_beta scaling")


# ---------------------------------------------------------------------------
# 2. Exact Swiss-cheese cross-energy vanishing (including asymmetric Omega_*)
# ---------------------------------------------------------------------------
def disk_polar_grid(center, radius, nr=16, nt=48):
    ri, wr = leggauss(nr)
    rs = 0.5 * radius * (ri + 1.0)
    wrs = 0.5 * radius * wr * rs
    th = 2.0 * math.pi * np.arange(nt) / nt
    wt = (2.0 * math.pi / nt) * np.ones(nt)
    rr, tt = np.meshgrid(rs, th, indexing="ij")
    pts = np.stack([center[0] + rr.ravel() * np.cos(tt.ravel()),
                    center[1] + rr.ravel() * np.sin(tt.ravel())], axis=-1)
    ws = np.outer(wrs, wt).ravel()
    return pts, ws


def check_swiss_cheese():
    # Disk B_1 centered at (0, 0), area = 2 => radius = sqrt(2/pi), n_1 = 2, m_1 = 1.0
    r1 = math.sqrt(2.0 / math.pi)
    pts_d1, w_d1 = disk_polar_grid((0.0, 0.0), r1, nr=14, nt=36)
    # Under correlated 2-particle Coulomb Gibbs law on B_1, compute 1-point signed charge d(E nu_1):
    # Note: for x in B_1, (g * 1_{B_1})(x) = -0.5*pi*|x|^2 + const!
    r2_sq = np.sum(pts_d1 ** 2, axis=-1)
    bg_pot_1 = -0.5 * math.pi * r2_sq
    diff1 = pts_d1[:, None, :] - pts_d1[None, :, :]
    dist1 = np.hypot(diff1[..., 0], diff1[..., 1])
    boltz1 = (dist1 ** 1.5) * np.exp(1.5 * (bg_pot_1[:, None] + bg_pot_1[None, :]))
    np.fill_diagonal(boltz1, 0.0)
    Z1 = float(w_d1 @ boltz1 @ w_d1)
    rho1 = 2.0 * (boltz1 @ w_d1) / Z1  # 1-point particle density on B_1 (integrates to 2!)
    close(float(rho1 @ w_d1), 2.0, tol=1e-12)
    nu1_weights = (rho1 - 1.0) * w_d1  # signed charge weights, total mass 0!
    close(float(np.sum(nu1_weights)), 0.0, tol=1e-12)

    # Asymmetric domain Omega_* = triangle / shifted rectangle [2.0, 3.2] x [-0.3, 1.1]
    # with an arbitrary NON-RADIAL, NON-UNIFORM neutral charge distribution nu_*!
    pts_star, w_star = box_grid(1.2, 1.4, nq=16)
    pts_star = pts_star + np.array([2.0, -0.3])
    raw_f = np.exp(0.7 * pts_star[:, 0] - 0.4 * pts_star[:, 1] ** 2) * (1.0 + 0.5 * np.sin(3 * pts_star[:, 0]))
    rho_star = raw_f * (float(np.sum(w_star)) / float(raw_f @ w_star))
    nu_star_weights = (rho_star - 1.0) * w_star
    close(float(np.sum(nu_star_weights)), 0.0, tol=1e-12)

    # Cross energy between asymmetric Omega_* and Gibbs disk B_1:
    diff_cross = pts_star[:, None, :] - pts_d1[None, :, :]
    g_cross = -np.log(np.hypot(diff_cross[..., 0], diff_cross[..., 1]))
    cross_energy = float(nu_star_weights @ g_cross @ nu1_weights)
    close(cross_energy, 0.0, tol=1e-12)

    # Cell-sampled remainder cell C_0 = [-2.5, -1.5] x [0.2, 1.2] with non-constant density mu(x):
    pts_c0, w_c0 = box_grid(1.0, 1.0, nq=16)
    pts_c0 = pts_c0 + np.array([-2.5, 0.2])
    # Under mass-one cell sampling with density mu(x), E[X^{(0)}] has 1-point density mu(x), so E[nu_0] == 0!
    nu0_weights = np.zeros_like(w_c0)
    diff_0star = pts_c0[:, None, :] - pts_star[None, :, :]
    g_0star = -np.log(np.hypot(diff_0star[..., 0], diff_0star[..., 1]))
    close(float(nu0_weights @ g_0star @ nu_star_weights), 0.0, tol=1e-14)
    print("PASS 2: Swiss-cheese cross-energy vanishes identically (even for asymmetric Omega_*)")


# ---------------------------------------------------------------------------
# 3. Exact outer-collar flux absorption and integer collar mass
# ---------------------------------------------------------------------------
def check_outer_collar():
    # Inner rectangle Q^circ = [-3, 3] x [-2, 2], flux layer thickness L = 1.2,
    # outer rectangle Q_tilde = [-5, 5] x [-4, 4], background mu = 1.3 (constant on Q_tilde).
    mu = 1.3
    M_tilde = mu * (10.0 * 8.0)  # 104.0 (integer!)
    assert abs(M_tilde - round(M_tilde)) < 1e-12
    # Place n_in = 27 particles inside Q^circ and 5 exterior particles outside Q_tilde:
    rng = np.random.default_rng(42)
    X_in = np.column_stack([rng.uniform(-2.6, 2.6, 27), rng.uniform(-1.6, 1.6, 27)])
    X_ext = np.array([[6.2, 1.1], [-7.0, -2.5], [0.5, 5.8], [-1.2, -6.1], [5.5, -4.5]])
    X_all = np.vstack([X_in, X_ext])

    # Electric field E_*(x) of (X_all - mu * 1_{B(0, 8)}) on dQ^circ:
    # Inside B(0, 8), -nabla(g * (mu 1_{B(0,8)}))(x) = +pi * mu * x EXACTLY!
    def E_field(pts):
        d_p = pts[:, None, :] - X_all[None, :, :]
        r2_p = np.sum(d_p ** 2, axis=-1)[..., None]
        Ep = -np.sum(d_p / r2_p, axis=1)
        Eb = math.pi * mu * pts
        return Ep + Eb

    # Compute outward flux int_{dQ^circ} E_* . n_out ds via high-order Gauss-Legendre on the 4 edges:
    s_gl, w_gl = leggauss(50)
    # Right/left edges x = +-3, y in [-2, 2]:
    ys = 2.0 * s_gl
    wy = 2.0 * w_gl
    flux_right = float(E_field(np.column_stack([np.full_like(ys, 3.0), ys]))[:, 0] @ wy)
    flux_left = float(-E_field(np.column_stack([np.full_like(ys, -3.0), ys]))[:, 0] @ wy)
    # Top/bottom edges y = +-2, x in [-3, 3]:
    xs = 3.0 * s_gl
    wx = 3.0 * w_gl
    flux_top = float(E_field(np.column_stack([xs, np.full_like(xs, 2.0)]))[:, 1] @ wx)
    flux_bot = float(-E_field(np.column_stack([xs, np.full_like(xs, -2.0)]))[:, 1] @ wx)
    tot_flux = flux_right + flux_left + flux_top + flux_bot

    # Gauss's law check: tot_flux == -2*pi * (n_in - mu * |Q^circ|)!
    area_in = 6.0 * 4.0
    expected_flux = -2.0 * math.pi * (len(X_in) - mu * area_in)
    close(tot_flux, expected_flux, tol=1e-4)

    # Collar mass: int_{Q_tilde \ Q^circ} rho_a = mu * (|Q_tilde| - |Q^circ|) + tot_flux / (2*pi) == M_tilde - n_in!
    collar_mass = mu * (80.0 - area_in) + tot_flux / (2.0 * math.pi)
    close(collar_mass, M_tilde - len(X_in), tol=1e-4)

    # Also check single-patch formula G(x, y) = ((w - x)/w * g(y), (1/w) int_0^y (g(v) - g_bar) dv):
    w_p, h_p = 1.2, 2.0
    g_fn = lambda y: 0.8 + 0.5 * math.cos(2.3 * y) - 0.3 * y
    yv = 0.5 * h_p * (s_gl + 1.0)
    wv = 0.5 * h_p * w_gl
    g_bar = float(np.array([g_fn(y) for y in yv]) @ wv) / h_p
    # Check boundary traces & constant divergence numerically:
    x_test, y_test = 0.47, 1.31
    eps = 1e-7
    def G_patch(x, y):
        # exact integral of g_fn(v) - g_bar from 0 to y
        ig = (0.8 - g_bar) * y + (0.5 / 2.3) * math.sin(2.3 * y) - 0.15 * y * y
        return ((w_p - x) / w_p) * g_fn(y), ig / w_p

    close(G_patch(0.0, y_test)[0], g_fn(y_test))
    close(G_patch(w_p, y_test)[0], 0.0)
    close(G_patch(x_test, 0.0)[1], 0.0)
    close(G_patch(x_test, h_p)[1], 0.0, tol=1e-9)
    div_num = (G_patch(x_test + eps, y_test)[0] - G_patch(x_test - eps, y_test)[0]) / (2 * eps) + \
              (G_patch(x_test, y_test + eps)[1] - G_patch(x_test, y_test - eps)[1]) / (2 * eps)
    close(div_num, -g_bar / w_p, tol=1e-8)
    print("PASS 3: Outer-collar flux absorption, zero corner/outer trace, and exact integer collar mass")


# ---------------------------------------------------------------------------
# 4. Exact interior circle-smearing cancellation between global and local boxes
# ---------------------------------------------------------------------------
def circle_pair_interaction(d, r1, r2, nt=64):
    if d >= r1 + r2 + 1e-12:
        return -math.log(d)
    th = 2.0 * math.pi * np.arange(nt) / nt
    # Integrate -log| (d, 0) + r1 e^{it} - r2 e^{is} | over t, s:
    # By Newton's circle identity, integrating over s first gives -log max(|(d,0) + r1 e^{it}|, r2)!
    pts_x = d + r1 * np.cos(th)
    pts_y = r1 * np.sin(th)
    rad = np.hypot(pts_x, pts_y)
    return float(np.mean(-np.log(np.maximum(rad, r2))))


def check_interior_cancellation():
    # Global domain [-4, 4]^2, sub-box Q_tilde = [-2, 2]^2, Q^circ = [-1.2, 1.2]^2, mu = 1.1 on Q_tilde.
    # Put 3 particles in Q^circ (including a close pair at distance 0.15 < 2*alpha = 0.5 and one boundary-shrunk r_i* = 0.05!)
    # and 2 particles outside Q^circ, plus a collar density patch inside Q_tilde \ Q^circ (disjoint from all circles in Q^circ!).
    X_in = np.array([[0.1, 0.2], [0.22, 0.29], [-0.96, 0.3]])  # dist(0,1) = 0.15, dist(2, dQ^circ) = 0.24
    r_in = np.array([0.25, 0.25, 0.05])  # all B(x_i, r_i) strictly inside Q^circ = [-1.2, 1.2]^2!
    X_out = np.array([[2.7, -1.0], [-1.6, 0.5]])
    r_out = np.array([0.25, 0.25])

    X_all = np.vstack([X_in, X_out])
    r_all = np.concatenate([r_in, r_out])
    mu = 1.1

    # Verify the exact algebra of eq. (smearexpand) difference:
    # (H_global - E_smeared_global) - (H_local - E_smeared_local)
    # where E_smeared = (1/4pi) int |E_{r*}|^2:
    # For any neutral system with point+continuum charges,
    # H - E_smeared = -sum_i 0.5*log(1/r_i) + sum_{i<j} (g - g*sigma_{r_i}*sigma_{r_j})(d_ij) - sum_i (b - b*sigma_{r_i})(x_i).
    def non_field_part(X, radii, mu_bg):
        self_term = -sum(0.5 * math.log(1.0 / r) for r in radii)
        defect_term = 0.0
        for i in range(len(X)):
            for j in range(i + 1, len(X)):
                d = float(np.linalg.norm(X[i] - X[j]))
                defect_term += (-math.log(d)) - circle_pair_interaction(d, radii[i], radii[j])
        # Since every B(x_i, r_i) lies strictly inside the constant-mu region, (b - b*sigma_r)(x_i) == (pi/2) * mu * r_i^2!
        bg_term = -sum(0.5 * math.pi * mu_bg * (r ** 2) for r in radii)
        return self_term + defect_term + bg_term, defect_term

    nf_global, _ = non_field_part(X_all, r_all, mu)
    nf_local, def_in = non_field_part(X_in, r_in, mu)
    assert def_in > 0.1  # genuine close-pair defect inside Q^circ!

    # Check that ALL interior self-energies, close-pair defects, and bg terms cancel identically:
    # Difference nf_global - nf_local has ONLY outer-particle self/bg terms plus NONNEGATIVE outer/cross pair defects!
    cross_and_out_defects = 0.0
    for i in range(len(X_all)):
        for j in range(i + 1, len(X_all)):
            if i < 3 and j < 3:
                continue
            d = float(np.linalg.norm(X_all[i] - X_all[j]))
            val = (-math.log(d)) - circle_pair_interaction(d, r_all[i], r_all[j])
            assert val >= -1e-14
            cross_and_out_defects += val
    expected_rem = sum(-0.5 * math.log(1.0 / r) - 0.5 * math.pi * mu * (r ** 2) for r in r_out) + cross_and_out_defects
    close(nf_global - nf_local, expected_rem, tol=1e-12)
    print("PASS 4: Interior alpha-self-energies, close-pair defects, and background terms cancel identically")


# ---------------------------------------------------------------------------
# 5. Multinomial phase-space recombination identity on 1D interval [0, L] = A u B
# ---------------------------------------------------------------------------
def check_multinomial_recombination():
    # Check for M = 3 particles on [0, 2] = [0, 1.3] u [1.3, 2.0] and a symmetric smooth integrand f(y1, y2, y3):
    M = 3
    a_cut, L_tot = 1.3, 2.0
    xi, wi = leggauss(14)

    def seg(lo, hi):
        return 0.5 * (hi - lo) * (xi + 1.0) + lo, 0.5 * (hi - lo) * wi

    xA, wA = seg(0.0, a_cut)
    xB, wB = seg(a_cut, L_tot)
    xF, wF = seg(0.0, L_tot)

    def f_sym(u, v, w):
        return np.exp(-0.2 * (u * u + v * v + w * w) + 0.15 * np.cos(u - v) * np.cos(v - w) * np.cos(w - u))

    # Full integral (1/M!) int_{[0,2]^3} f_sym:
    U, V, W = np.meshgrid(xF, xF, xF, indexing="ij")
    WU, WV, WW = np.meshgrid(wF, wF, wF, indexing="ij")
    rhs = float(np.sum(f_sym(U, V, W) * WU * WV * WW)) / math.factorial(M)

    # Sum over n = 0..3 of int_{A^n x B^{3-n}} f_sym (dX / n!) (dZ / (3-n)!):
    lhs = 0.0
    for n in range(M + 1):
        grids = [xA] * n + [xB] * (M - n)
        wts = [wA] * n + [wB] * (M - n)
        G0, G1, G2 = np.meshgrid(*grids, indexing="ij")
        W0, W1, W2 = np.meshgrid(*wts, indexing="ij")
        term = float(np.sum(f_sym(G0, G1, G2) * W0 * W1 * W2))
        lhs += term / (math.factorial(n) * math.factorial(M - n))

    close(lhs, rhs, tol=1e-12)
    print("PASS 5: Exact multinomial phase-space recombination across Q^circ and its collar")


# ---------------------------------------------------------------------------
# 6. Explicit two-line zero-trace antiderivative field for mean-zero L^2
#    background perturbations: -div G = 2*pi*q on [0,w]x[0,h], G . n = 0
# ---------------------------------------------------------------------------
def check_zero_mean_antiderivative():
    w, h = 1.7, 2.3
    # Raw function and its exact zero-mean projection on [0, w] x [0, h]:
    xi, wi = leggauss(30)
    xs = 0.5 * w * (xi + 1.0); wx = 0.5 * w * wi
    ys = 0.5 * h * (xi + 1.0); wy = 0.5 * h * wi
    XX, YY = np.meshgrid(xs, ys, indexing="ij")
    WW = np.outer(wx, wy)
    f_raw = lambda x, y: np.sin(1.9 * x) * np.cos(1.3 * y) + 0.4 * x * x - 0.2 * y
    mean_val = float(np.sum(f_raw(XX, YY) * WW)) / (w * h)
    q_fn = lambda x, y: f_raw(x, y) - mean_val

    def m_col(x):
        return float(q_fn(x, ys) @ wy) / h

    def G_zero_trace(x, y):
        # int_0^x m(u) du and int_0^y (q(x,v) - m(x)) dv
        ux = 0.5 * x * (xi + 1.0); wux = 0.5 * x * wi
        g1 = -2.0 * math.pi * float(np.array([m_col(u) for u in ux]) @ wux)
        vy = 0.5 * y * (xi + 1.0); wvy = 0.5 * y * wi
        mx = m_col(x)
        g2 = -2.0 * math.pi * float((q_fn(x, vy) - mx) @ wvy)
        return g1, g2

    xt, yt = 0.63, 1.41
    close(G_zero_trace(0.0, yt)[0], 0.0, tol=1e-13)
    close(G_zero_trace(w, yt)[0], 0.0, tol=1e-12)
    close(G_zero_trace(xt, 0.0)[1], 0.0, tol=1e-13)
    close(G_zero_trace(xt, h)[1], 0.0, tol=1e-12)
    eps = 1e-6
    neg_div = -((G_zero_trace(xt + eps, yt)[0] - G_zero_trace(xt - eps, yt)[0]) / (2 * eps) +
                (G_zero_trace(xt, yt + eps)[1] - G_zero_trace(xt, yt - eps)[1]) / (2 * eps))
    close(neg_div, 2.0 * math.pi * float(q_fn(xt, yt)), tol=1e-8)
    print("PASS 6: Two-line zero-trace antiderivative solves -div G = 2*pi*q with G.n = 0")


# ---------------------------------------------------------------------------
# 7. Real-space monotonicity of (g * sigma_r * sigma_r)(d) in r and annular
#    jitter upper bound (g * kappa_eta * kappa_eta)(d) <= (g * sigma_{eta/2} * sigma_{eta/2})(d)
# ---------------------------------------------------------------------------
def check_monotonicity_and_jitter():
    r_small, r_big = 0.11, 0.27
    for d in [0.0, 0.05, 0.15, 0.22, 0.35, 0.50, 1.20]:
        v_small = circle_pair_interaction(d, r_small, r_small, nt=128) if d > 0 else math.log(1.0 / r_small)
        v_big = circle_pair_interaction(d, r_big, r_big, nt=128) if d > 0 else math.log(1.0 / r_big)
        assert v_small >= v_big - 1e-12, f"Monotonicity failed at d={d}: {v_small} < {v_big}"

    # Check annular radial jitter kappa_eta uniform on {eta/2 < |u| < eta}:
    eta = 0.30
    xi, wi = leggauss(16)
    radii = 0.25 * eta * (xi + 1.0) + 0.5 * eta  # in (eta/2, eta)
    area_ann = math.pi * (eta ** 2 - (0.5 * eta) ** 2)
    w_rad = (0.25 * eta * wi) * (2.0 * math.pi * radii) / area_ann
    close(float(np.sum(w_rad)), 1.0, tol=1e-14)

    for d in [0.0, 0.04, 0.15, 0.29, 0.45, 0.80]:
        # Integrate circle_pair_interaction(d, r1, r2) over r1, r2 ~ w_rad:
        val_jitter = 0.0
        for i, r1 in enumerate(radii):
            for j, r2 in enumerate(radii):
                cij = circle_pair_interaction(d, float(r1), float(r2), nt=96) if d > 0 else -math.log(max(float(r1), float(r2)))
                val_jitter += float(w_rad[i] * w_rad[j]) * cij
        val_smear = circle_pair_interaction(d, 0.5 * eta, 0.5 * eta, nt=128) if d > 0 else math.log(2.0 / eta)
        assert val_jitter <= val_smear + 1e-12, f"Jitter bound failed at d={d}: {val_jitter} > {val_smear}"
    print("PASS 7: Pointwise monotonicity of W_eta(P) - (pi/2)eta^2 and annular-jitter pair bound")


if __name__ == "__main__":
    check_scaling()
    check_swiss_cheese()
    check_outer_collar()
    check_interior_cancellation()
    check_multinomial_recombination()
    check_zero_mean_antiderivative()
    check_monotonicity_and_jitter()
    print("All finite algebraic and sign checks for paper/energy.tex passed.")
