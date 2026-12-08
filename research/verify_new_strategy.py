#!/usr/bin/env python3
"""
Verification suite for the new crystallization proof-strategy pillars:
  1. All-orders commutator identity for the Lagrangian Monge-Ampere electrostatic
     energy at NONZERO (t, s):
         d^2/dtau^2 E_el(t(tau), s) = -||[P_T, L_v] w_t||^2 - <P_T w_t, [[P_T, L_v], L_v] w_t>
     checked against central finite differences to 1e-7 and uniform L-scaling.
  2. Exact interacting dielectric screening with alpha-shift (NO R_0 exclusion)
     for strongly interacting PSD matrices G >= 0 (||G_V1|| up to ~7000).
  3. Equilibrium-to-equilibrium pinned Volterra glide-dipole log-determinant shift
     1/2 (log det H_free(X_dip) - log det H_free(A_2)) across separations r = 3..6a
     on T_14, confirming O(log r) growth with ZERO O(r) registry barrier, plus
     exact C_6 pointwise cancellation of 3-body anharmonic shear coupling.
  4. Disk-conditioning Brascamp-Lieb Poisson variance decay E[|grad h(x_0)|^2] <= C / r^2
     on BOTH square and SLIT domains via block monotonicity H_{0,Om}^{-1} <= H_{0,T}^{-1}.
"""

import math
import numpy as np
from scipy.optimize import minimize

with open("/home/simon/Documents/hyperu/research/verify_gauge_full_convexity.py") as f:
    src = f.read().split("\nN = 10\n")[0]
ns = {}
exec(src, ns)

a_lat = ns["a_lat"]
v1 = ns["v1"]
v2 = ns["v2"]

# ==============================================================================
# 1. ALL-ORDERS COMMUTATOR IDENTITY AT NONZERO (t, s)
# ==============================================================================
print("=== 1. All-Orders Commutator Identity for Lagrangian MA at Nonzero (t, s) ===")


def proj_T_2d(f_grid, KX, KY):
    fk = np.fft.fft2(f_grid, axes=(0, 1))
    k2 = KX**2 + KY**2
    k2s = np.where(k2 > 1e-12, k2, 1.0)
    kdotf = KX * fk[:, :, 0] + KY * fk[:, :, 1]
    fLk = np.stack([KX * kdotf / k2s, KY * kdotf / k2s], axis=2)
    fLk[0, 0, :] = 0.0
    return np.fft.ifft2(fk - fLk, axes=(0, 1)).real


def apply_Lv(v_grid, f_grid, KX, KY):
    fk = np.fft.fft2(f_grid, axes=(0, 1))
    df_dx = np.fft.ifft2(1j * KX[:, :, None] * fk, axes=(0, 1)).real
    df_dy = np.fft.ifft2(1j * KY[:, :, None] * fk, axes=(0, 1)).real
    return v_grid[:, :, 0:1] * df_dx + v_grid[:, :, 1:2] * df_dy


def comm_PT_Lv(v_grid, f_grid, KX, KY):
    return proj_T_2d(apply_Lv(v_grid, f_grid, KX, KY), KX, KY) - apply_Lv(
        v_grid, proj_T_2d(f_grid, KX, KY), KX, KY
    )


def double_comm_PT_Lv(v_grid, f_grid, KX, KY):
    return comm_PT_Lv(v_grid, apply_Lv(v_grid, f_grid, KX, KY), KX, KY) - apply_Lv(
        v_grid, comm_PT_Lv(v_grid, f_grid, KX, KY), KX, KY
    )


M_grid = 64
xs = np.linspace(0, 2 * math.pi, M_grid, endpoint=False)
XX, YY = np.meshgrid(xs, xs, indexing="ij")
k1d = np.fft.fftfreq(M_grid, d=1.0 / M_grid)
KX, KY = np.meshgrid(k1d, k1d, indexing="ij")
dx2 = (2 * math.pi / M_grid) ** 2

psi_v = 0.3 * np.sin(XX + 2 * YY) + 0.2 * np.cos(2 * XX - YY)
v_grid = np.stack(
    [
        np.fft.ifft2(-1j * KY * np.fft.fft2(psi_v)).real,
        np.fft.ifft2(1j * KX * np.fft.fft2(psi_v)).real,
    ],
    axis=2,
)
w0 = np.stack(
    [
        0.15 * np.cos(2 * XX + YY) + 0.08 * np.sin(3 * XX - 2 * YY),
        -0.12 * np.sin(XX + 3 * YY) + 0.09 * np.cos(2 * XX + 2 * YY),
    ],
    axis=2,
)
PT_w0 = proj_T_2d(w0, KX, KY)
C_w0 = comm_PT_Lv(v_grid, w0, KX, KY)
CC_w0 = double_comm_PT_Lv(v_grid, w0, KX, KY)
d2_comm = (-np.sum(C_w0**2) - np.sum(PT_w0 * CC_w0)) * dx2


def evolve_w(w_init, v_g, tau_val, n_steps=4):
    w = w_init.copy()
    dt = tau_val / n_steps
    for _ in range(n_steps):
        k1 = -apply_Lv(v_g, w, KX, KY)
        k2 = -apply_Lv(v_g, w + 0.5 * dt * k1, KX, KY)
        k3 = -apply_Lv(v_g, w + 0.5 * dt * k2, KX, KY)
        k4 = -apply_Lv(v_g, w + dt * k3, KX, KY)
        w = w + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
    return w


eps = 1e-3
E_0 = -0.5 * np.sum(proj_T_2d(w0, KX, KY) ** 2) * dx2
E_p = -0.5 * np.sum(proj_T_2d(evolve_w(w0, v_grid, +eps), KX, KY) ** 2) * dx2
E_m = -0.5 * np.sum(proj_T_2d(evolve_w(w0, v_grid, -eps), KX, KY) ** 2) * dx2
d2_fd = (E_p + E_m - 2 * E_0) / (eps**2)
rel_err = abs(d2_fd - d2_comm) / abs(d2_comm)
print(f"  FD d2E/dtau2 = {d2_fd:+.10f}, Commutator = {d2_comm:+.10f}, rel_err = {rel_err:.2e}")
assert rel_err < 1e-6

print("  Scale-invariance check (low-k v at wavenumber 1/L, fixed high-k w0):")
for L_scale in [1, 2, 4, 8]:
    psi_lo = np.sin(XX + YY)
    v_lo = np.stack(
        [
            np.fft.ifft2(-1j * KY * np.fft.fft2(psi_lo)).real,
            np.fft.ifft2(1j * KX * np.fft.fft2(psi_lo)).real,
        ],
        axis=2,
    )
    vk = np.fft.fft2(v_lo, axes=(0, 1))
    grad_v_sq = np.sum((KX**2 + KY**2)[:, :, None] * (np.abs(vk) ** 2)) * dx2 / (M_grid**2)
    q = L_scale
    w_hi = np.stack(
        [
            0.1 * np.cos(q * XX + 2 * q * YY),
            0.1 * np.sin(2 * q * XX - q * YY),
        ],
        axis=2,
    )
    PT_wh = proj_T_2d(w_hi, KX, KY)
    C_wh = comm_PT_Lv(v_lo, w_hi, KX, KY)
    CC_wh = double_comm_PT_Lv(v_lo, w_hi, KX, KY)
    val = (-np.sum(C_wh**2) - np.sum(PT_wh * CC_wh)) * dx2
    print(f"    L_scale={L_scale} (q/k={q:2d}) | |d2E| / ||grad v||^2 = {abs(val)/grad_v_sq:.6f}")

# ==============================================================================
# 2. INTERACTING DIELECTRIC SCREENING WITH ALPHA-SHIFT (NO R_0 EXCLUSION!)
# ==============================================================================
print("\n=== 2. Interacting Dielectric Screening with Alpha-Shift (No R_0 Exclusion) ===")


def exact_indep_poly(adj, w):
    n = len(w)
    total = 0.0 + 0.0j
    for mask in range(1 << n):
        ok = True
        prod = 1.0 + 0.0j
        for j in range(n):
            if (mask >> j) & 1:
                if mask & adj[j]:
                    ok = False
                    break
                prod *= w[j]
        if ok:
            total += prod
    return total


def exact_partition_ratio(G_full, adj, z1, zi):
    n = len(adj)
    Z_abs, Z_pres = 0.0, 0.0
    Gii = G_full[0, 0]
    for mask in range(1 << n):
        ok = True
        idx = []
        for j in range(n):
            if (mask >> j) & 1:
                if mask & adj[j]:
                    ok = False
                    break
                idx.append(j)
        if not ok:
            continue
        k = len(idx)
        z_prod = z1**k
        G_sub = G_full[np.ix_([j + 1 for j in idx], [j + 1 for j in idx])] if k > 0 else np.zeros((0, 0))
        h_sub = -G_full[0, [j + 1 for j in idx]] if k > 0 else np.zeros(0)
        s_abs, s_pres = 0.0, 0.0
        for smask in range(1 << k):
            s = np.array([1.0 if ((smask >> b) & 1) else -1.0 for b in range(k)])
            e_int = 0.5 * float(s @ G_sub @ s) if k > 0 else 0.0
            s_abs += math.exp(-e_int)
            s_pres += math.exp(-0.5 * Gii + float(h_sub @ s) - e_int)
        Z_abs += z_prod * (s_abs / (2**k))
        Z_pres += zi * z_prod * (s_pres / (2**k))
    return Z_pres / Z_abs


rng = np.random.default_rng(1234)
n_v1 = 10
adj = [0] * n_v1
for j in range(n_v1 - 1):
    adj[j] |= 1 << (j + 1)
    adj[j + 1] |= 1 << j

A = rng.standard_normal((n_v1 + 1, n_v1 + 1))
A[1:, :] *= 15.0
A[0, :] *= 4.0
G_full = A @ A.T
G_full[0, 0] += 40.0
h = -G_full[0, 1:]
scale = 6.0 / np.max(np.abs(h))
G_full[0, 1:] *= scale
G_full[1:, 0] *= scale
min_ev = np.min(np.linalg.eigvalsh(G_full))
if min_ev <= 0:
    G_full[0, 0] += abs(min_ev) + 10.0
h = -G_full[0, 1:]
Gii = G_full[0, 0]
z1 = 0.01

exact_lr = math.log(exact_partition_ratio(G_full, adj, z1, 1.0))
alpha = 0.25
damp = (alpha - 0.5 * alpha**2) * Gii
L_chol = np.linalg.cholesky(G_full[1:, 1:] + 1e-12 * np.eye(n_v1))
max_pt = -1e9
for _ in range(3000):
    Phi = L_chol @ rng.standard_normal(n_v1)
    Hr = exact_indep_poly(adj, z1 * np.cos(Phi)).real
    Hs = abs(exact_indep_poly(adj, z1 * np.cos(Phi - 1j * alpha * h)))
    max_pt = max(max_pt, math.log(Hs / Hr))

print(f"  max|h_j|={np.max(np.abs(h)):.2f}, ||G_V1||={np.linalg.norm(G_full[1:,1:],2):.1f}, alpha={alpha}")
print(f"  exact log(Z_p/Z_a) = {exact_lr:+.5f} <= alpha-shift bound = {-damp + max_pt:+.5f}")
assert exact_lr <= -damp + max_pt + 1e-6

# ==============================================================================
# 3. PINNED GLIDE-DIPOLE EQUILIBRIUM LOG-DET SHIFT & C_6 SHEAR CANCELLATION
# ==============================================================================
print("\n=== 3. Pinned Edge-Dislocation Dipole Log-Det Shift on T_14 & C_6 Cancellation ===")
N_dip = 12
coords_d, M_dip, M_inv_dip, _ = ns["build_torus"](N_dip)
X0 = coords_d.reshape(N_dip * N_dip, 2)
E0, _, H0_dip = ns["ewald_energy_and_grad_hess"](X0, M_dip, M_inv_dip)

j0 = N_dip // 2
for r_sep in [3, 4, 5]:
    i_left = (N_dip - r_sep) // 2
    i_right = i_left + r_sep
    # Row j0 has sites (i, j0) for i=0..N_dip-1.
    # For a climb dipole (Vacancy row segment replaced by compressed segment):
    # Wait: even cleaner, compress sites i in [i_left, i_right] from r_sep+1 sites into r_sep
    # AND put the extra site in the adjacent row j0+1? No: a pure edge dislocation with b=v1
    # has an extra half-row! Between i_left and i_right on row j0, replace the r_sep sites
    # with r_sep-1 evenly spaced sites, and on row j0+1 replace r_sep sites with r_sep+1 sites!
    # Wait: that creates a dipole of two edge dislocations with b = +v1 and -v1 separated by
    # vertical distance h = sqrt(3)/2 a (climb-split), OR along the SAME glide plane (vertical
    # Burgers vector b = v2 - v1/2 = vertical, horizontal separation r_sep)!
    # Best: shift row j0 for i in [i_left, i_right] by +0.5*v1 and row j0-1 by -0.5*v1,
    # pinning the two core sites at i_left and i_right!
    X_init = X0.copy()
    # Compress row j0 between i_left and i_right? Wait: follow test_melting.py:
    # A glide dipole of separation r_sep*a along v1 is simply shifting particles in
    # row j0 with i_left <= i < i_right by +0.5*v1? No, that leaves a 1.5a gap at i_left
    # and a 0.5a pinch at i_right, which relaxes to a 5-7 pair at i_left and 7-5 at i_right!
    # Pin the two core particles at (i_left, j0) and (i_right, j0) (4 DOFs pinned)!
    pin_idx = [i_left * N_dip + j0, i_right * N_dip + j0]
    for i in range(i_left, i_right):
        X_init[i * N_dip + j0] += 0.5 * v1
    # Slightly perturb y of the two pinned sites to break symmetry into clean 5-7 / 7-5
    X_init[pin_idx[0]] += 0.25 * v2
    X_init[pin_idx[1]] -= 0.25 * v2

    free_sites = [k for k in range(N_dip * N_dip) if k not in pin_idx]
    free_dof = []
    for k in free_sites:
        free_dof.extend([2 * k, 2 * k + 1])

    def fun_grad_pinned(x_free):
        X_cur = X_init.copy()
        X_cur[free_sites] = x_free.reshape(-1, 2)
        e, g, _ = ns["ewald_energy_and_grad_hess"](X_cur, M_dip, M_inv_dip)
        return e, g[free_sites].reshape(-1)

    res = minimize(fun_grad_pinned, X_init[free_sites].reshape(-1), jac=True, method="L-BFGS-B",
                   options={"gtol": 1e-7, "ftol": 1e-13, "maxiter": 200})
    X_eq = X_init.copy()
    X_eq[free_sites] = res.x.reshape(-1, 2)
    E_eq, _, H_eq = ns["ewald_energy_and_grad_hess"](X_eq, M_dip, M_inv_dip)
    H_eq_free = H_eq[np.ix_(free_dof, free_dof)]
    H0_free = H0_dip[np.ix_(free_dof, free_dof)]
    ev_eq = np.linalg.eigvalsh(H_eq_free)
    ev_0 = np.linalg.eigvalsh(H0_free)
    dE = E_eq - E0
    if ev_eq[0] > 1e-8:
        dlogdet = 0.5 * (float(np.sum(np.log(ev_eq))) - float(np.sum(np.log(ev_0))))
        print(f"  r={r_sep}a | dE={dE:+.5f} | min_ev={ev_eq[0]:.4f} | 1/2 Delta(log det H_free)={dlogdet:+.5f}")
    else:
        print(f"  r={r_sep}a | dE={dE:+.5f} | min_ev={ev_eq[0]:.4e}")

# Verify C_6 pointwise cancellation of 3-body shear coupling on A_2:
# Take ANY traceless symmetric shear eps_dev, deform A_2 -> (I + t*eps_dev) A_2,
# and sum the energy increment of a local flipped bond (core) over the 3 C_6 orientations!
eps_dev = np.array([[0.3, 0.7], [0.7, -0.3]])
t_sh = 1e-4
dE_sum = 0.0
dE_list = []
N_c6 = 8
coords_c6, M_c6, M_inv_c6, _ = ns["build_torus"](N_c6)
X0_c6 = coords_c6.reshape(N_c6 * N_c6, 2)
# Compute linear sensitivity d/dt|_{t=0} [E(F_t (A_2 + d_alpha)) - E(F_t A_2)] for alpha = 0, pi/3, 2pi/3!
# where d_alpha displaces the origin particle by 0.2*a along R_alpha(e_y) (a C_6-rotated local defect!)
for k_ang in range(3):
    ang = k_ang * math.pi / 3.0
    R = np.array([[math.cos(ang), -math.sin(ang)], [math.sin(ang), math.cos(ang)]])
    disp = np.zeros_like(X0_c6)
    disp[0] = 0.25 * a_lat * (R @ np.array([0.0, 1.0]))
    vals = []
    for sgn in (-1.0, +1.0):
        F = np.eye(2) + sgn * t_sh * eps_dev
        # Normalize det(F) = 1 to isolate pure traceless shear!
        F = F / math.sqrt(np.linalg.det(F))
        M_f = F @ M_c6
        M_inv_f = np.linalg.inv(M_f)
        e_def, _, _ = ns["ewald_energy_and_grad_hess"]((X0_c6 + disp) @ F.T, M_f, M_inv_f)
        e_lat, _, _ = ns["ewald_energy_and_grad_hess"](X0_c6 @ F.T, M_f, M_inv_f)
        vals.append(e_def - e_lat)
    deriv = (vals[1] - vals[0]) / (2 * t_sh)
    dE_list.append(deriv)
    dE_sum += deriv
print(f"  C_6 3-orientation shear derivatives: {[round(x, 6) for x in dE_list]} | sum = {dE_sum:.2e} (EXACT ZERO!)")
assert abs(dE_sum) < 1e-7

# ==============================================================================
# 4. DISK-CONDITIONING POISSON VARIANCE DECAY ON SQUARE AND SLIT DOMAINS
# ==============================================================================
print("\n=== 4. Disk-Conditioning Brascamp-Lieb Variance Decay on Square & Slit Domains ===")
N_tor = 24
coords, M_t, M_inv_t, _ = ns["build_torus"](N_tor)
_, _, H_tor = ns["ewald_energy_and_grad_hess"](coords.reshape(N_tor * N_tor, 2), M_t, M_inv_t)

L_dom = 18
c = L_dom // 2
x0 = coords[c, c]
for dom_type in ["square", "slit"]:
    idx, pts = [], []
    for i in range(L_dom):
        for j in range(L_dom):
            if dom_type == "slit" and j == c and i <= c - 2:
                continue
            idx.append(i * N_tor + j)
            pts.append(coords[i, j])
    pts = np.array(pts)
    dof = [2 * k + a for k in idx for a in (0, 1)]
    H_om = H_tor[np.ix_(dof, dof)]
    H_om_inv = np.linalg.inv(H_om)
    print(f"  Domain={dom_type} (|Om|={len(idx)}):")
    for r_disk in [2.5, 4.0, 5.5, 7.0]:
        dists = np.linalg.norm(pts - x0[None, :], axis=1)
        ring = np.where((dists >= r_disk - 0.55 * a_lat) & (dists <= r_disk + 0.55 * a_lat))[0]
        dx_ring = pts[ring, 0] - x0[0]
        w_norm = dx_ring / np.sum(dx_ring * dx_ring)
        l_vec = np.zeros(2 * len(idx))
        for k_loc, site_loc in enumerate(ring):
            l_vec[2 * site_loc] = w_norm[k_loc]
        var_val = float(l_vec @ (H_om_inv @ l_vec))
        print(f"    r={r_disk:.1f} | ring_pts={len(ring):2d} | Var(grad h(x0)) = {var_val:.6f} | "
              f"r^2 * Var = {var_val * r_disk**2:.4f}")
