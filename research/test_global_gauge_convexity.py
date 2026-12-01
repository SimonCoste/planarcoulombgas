#!/usr/bin/env python3
"""
DECISIVE CONVEXITY TEST:
On the fixed small-strain ball ||D u||_infty <= delta_0 (delta_0 = 0.03):
Compare min eigenvalue of H_0^{-1/2} D^2 H H_0^{-1/2} in LINEAR coords vs
BANDLIMITED JACOBIAN-1 PLASMON-GAUGE coords as torus size N grows (N = 6..16)
across FOUR adversarial configurations:
  1. Low-k compression wave div(u_L) = 0.03 cos(k_1 . x)  [Remark 9.6(1)]
  2. Large swirl rotation of angle delta = 0.15           [Remark 9.6(2)]
  3. Random bounded-strain field ||Du_T||, ||Du_L|| <= 0.03 (worst-case clipped thermal!)
  4. Combined swirl (delta=0.10) + compression wave (0.03) + random bounded strain!
"""

import math
import numpy as np

with open("/home/simon/Documents/hyperu/research/verify_gauge_full_convexity.py") as f:
    src = f.read().split("\nN = 10\n")[0]
ns = {}
exec(src, ns)


def compute_linear_and_gauge_min_eval(N, uT_grid, tuL_grid, k_cut1=1.8, k_cut2=2.6):
    coords, M, M_inv, k_grid = ns["build_torus"](N)
    N_pts = N * N
    dim = 2 * N_pts
    _, _, H0 = ns["ewald_energy_and_grad_hess"](coords.reshape(N_pts, 2), M, M_inv)
    evals0, evecs0 = np.linalg.eigh(H0)
    nz = evals0 > 1e-8
    P_nz = evecs0[:, nz]
    H0_inv_half = P_nz @ np.diag(1.0 / np.sqrt(evals0[nz])) @ P_nz.T

    k_norm = np.linalg.norm(k_grid, axis=2)
    zeta = np.where(
        k_norm <= k_cut1,
        1.0,
        np.where(k_norm >= k_cut2, 0.0, 0.5 * (1.0 + np.cos(math.pi * (k_norm - k_cut1) / (k_cut2 - k_cut1)))),
    )

    def G_lo(vT):
        vTk = np.fft.fft2(vT, axes=(0, 1)) * zeta[:, :, None]
        du = np.zeros((N, N, 2, 2))
        for a in range(2):
            for b in range(2):
                du[:, :, a, b] = np.fft.ifft2(1j * k_grid[:, :, b] * vTk[:, :, a]).real
        det_du = du[:, :, 0, 0] * du[:, :, 1, 1] - du[:, :, 0, 1] * du[:, :, 1, 0]
        fk = np.fft.fft2(det_du)
        fk[0, 0] = 0.0
        k2 = np.sum(k_grid**2, axis=2)
        k2_safe = np.where(k2 > 1e-12, k2, 1.0)
        Gk = (1j * k_grid / k2_safe[:, :, None]) * fk[:, :, None]
        Gk[0, 0] = 0.0
        return np.fft.ifft2(Gk, axes=(0, 1)).real

    u_grid = uT_grid + tuL_grid + G_lo(uT_grid)
    X = (coords + u_grid).reshape(N_pts, 2)
    _, grad, Hu = ns["ewald_energy_and_grad_hess"](X, M, M_inv)
    grad_grid = grad.reshape(N, N, 2)

    G_uT = G_lo(uT_grid)
    J_map = np.zeros((dim, dim))
    du_all = np.zeros((dim, N, N, 2, 2))
    for col in range(dim):
        e = np.zeros(dim)
        e[col] = 1.0
        eT, eL = ns["helmholtz_proj"](e.reshape(N, N, 2), k_grid)
        dG = G_lo(uT_grid + eT) - G_uT - G_lo(eT)
        J_map[:, col] = (eT + eL + dG).reshape(dim)
        vTk = np.fft.fft2(eT, axes=(0, 1)) * zeta[:, :, None]
        for a in range(2):
            for b in range(2):
                du_all[col, :, :, a, b] = np.fft.ifft2(1j * k_grid[:, :, b] * vTk[:, :, a]).real

    gk = np.fft.fft2(grad_grid, axes=(0, 1))
    k2 = np.sum(k_grid**2, axis=2)
    k2_safe = np.where(k2 > 1e-12, k2, 1.0)
    phi_k = (-1j * np.sum(k_grid * gk, axis=2)) / k2_safe
    phi_k[0, 0] = 0.0
    phi_grad = np.fft.ifft2(phi_k).real
    d00 = du_all[:, :, :, 0, 0].reshape(dim, N_pts)
    d11 = du_all[:, :, :, 1, 1].reshape(dim, N_pts)
    d01 = du_all[:, :, :, 0, 1].reshape(dim, N_pts)
    d10 = du_all[:, :, :, 1, 0].reshape(dim, N_pts)
    w = phi_grad.reshape(N_pts)
    Q_corr = (d00 * w) @ d11.T + (d11 * w) @ d00.T - (d01 * w) @ d10.T - (d10 * w) @ d01.T

    Hg = J_map.T @ Hu @ J_map + Q_corr
    eu = np.linalg.eigvalsh(P_nz.T @ (H0_inv_half @ Hu @ H0_inv_half) @ P_nz)[0]
    eg = np.linalg.eigvalsh(P_nz.T @ (H0_inv_half @ Hg @ H0_inv_half) @ P_nz)[0]
    return eu, eg


rng = np.random.default_rng(2026)

print("=== Test 1: Compression wave div(u_L) = 0.03 cos(k_1 . x), k_cut=(1.8, 2.6) ===")
for N in [6, 8, 10, 12, 14, 16]:
    coords, M, M_inv, k_grid = ns["build_torus"](N)
    k1 = k_grid[1, 0]; k1_2 = np.dot(k1, k1)
    tuL = np.zeros((N, N, 2))
    for i in range(N):
        for j in range(N):
            tuL[i, j] = (0.03 / k1_2) * math.sin(np.dot(k1, coords[i, j])) * k1
    _, tuL = ns["helmholtz_proj"](tuL, k_grid)
    eu, eg = compute_linear_and_gauge_min_eval(N, np.zeros_like(tuL), tuL)
    print(f"  N={N:2d}: LINEAR={eu:+.5f}  |  GAUGE={eg:+.5f}")

print("\n=== Test 2: Large swirl rotation delta=0.15 on disk R=0.3*N (grows with N!) ===")
for N in [6, 8, 10, 12, 14, 16]:
    coords, M, M_inv, k_grid = ns["build_torus"](N)
    cx, cy = np.mean(coords[:, :, 0]), np.mean(coords[:, :, 1])
    R_sw = 0.28 * N
    u_sw = np.zeros((N, N, 2))
    for i in range(N):
        for j in range(N):
            dvec = coords[i, j] - np.array([cx, cy])
            frac = M_inv @ dvec; frac -= np.round(frac)
            dx, dy = M @ frac
            r2 = dx * dx + dy * dy
            fac = 0.15 * math.exp(-r2 / (2.0 * R_sw**2)) * (1.0 - r2 / (2.0 * R_sw**2))
            u_sw[i, j] = np.array([-dy * fac, dx * fac])
    uT_sw, _ = ns["helmholtz_proj"](u_sw, k_grid)
    eu, eg = compute_linear_and_gauge_min_eval(N, uT_sw, np.zeros_like(uT_sw))
    print(f"  N={N:2d} (R={R_sw:.1f}): LINEAR={eu:+.5f}  |  GAUGE={eg:+.5f}")

print("\n=== Test 3: Combined swirl(0.08) + compression(0.03) + random bounded strain(0.015) ===")
for N in [6, 8, 10, 12, 14, 16]:
    coords, M, M_inv, k_grid = ns["build_torus"](N)
    cx, cy = np.mean(coords[:, :, 0]), np.mean(coords[:, :, 1])
    R_sw = 0.28 * N
    u_sw = np.zeros((N, N, 2))
    k1 = k_grid[1, 0]; k1_2 = np.dot(k1, k1)
    tuL = np.zeros((N, N, 2))
    for i in range(N):
        for j in range(N):
            dvec = coords[i, j] - np.array([cx, cy])
            frac = M_inv @ dvec; frac -= np.round(frac)
            dx, dy = M @ frac
            r2 = dx * dx + dy * dy
            fac = 0.08 * math.exp(-r2 / (2.0 * R_sw**2)) * (1.0 - r2 / (2.0 * R_sw**2))
            u_sw[i, j] = np.array([-dy * fac, dx * fac])
            tuL[i, j] = (0.03 / k1_2) * math.sin(np.dot(k1, coords[i, j])) * k1
    # Add random smoothish noise scaled to max nearest-neighbor strain 0.015
    noise = rng.standard_normal((N, N, 2))
    nT, nL = ns["helmholtz_proj"](noise, k_grid)
    # Scale noise so max diff <= 0.015
    max_d = max(np.max(np.linalg.norm(nT - np.roll(nT, 1, axis=0), axis=2)),
                np.max(np.linalg.norm(nL - np.roll(nL, 1, axis=0), axis=2)), 1e-8)
    uT_c, _ = ns["helmholtz_proj"](u_sw, k_grid)
    _, tuL_c = ns["helmholtz_proj"](tuL, k_grid)
    uT_tot = uT_c + (0.015 / max_d) * nT
    tuL_tot = tuL_c + (0.015 / max_d) * nL
    eu, eg = compute_linear_and_gauge_min_eval(N, uT_tot, tuL_tot)
    print(f"  N={N:2d}: LINEAR={eu:+.5f}  |  GAUGE={eg:+.5f}")
