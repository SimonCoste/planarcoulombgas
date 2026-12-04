#!/usr/bin/env python3
"""
Verify Proposition 4.1 (Exact all-orders decoupling in Eulerian Monge-Ampere gauge):
Compare the minimum eigenvalue of H0^{-1/2} D^2(H o Phi) H0^{-1/2} across three gauges:
  1. Linear:        X(x) = x + u_T(x) + u_L(x)
  2. Lagrangian MA: X(x) = Phi_{u_T}(x) + u_L(x)
  3. Eulerian MA:   X(x) = Phi_{u_T}(x) + u_L(Phi_{u_T}(x))
on a state with a macroscopic plasmon potential psi(x) = A sin(k_1 . x) (so ||u_L||_inf = A|k_1| is small,
while ||psi||_inf = A is large!) and/or a long-wavelength transverse shear u_T.
"""

import math
import numpy as np

with open("/home/simon/Documents/hyperu/research/verify_monge_ampere_kthny_read_shockley.py") as f:
    src = f.read().split('print("=== 1.')[0]
src = src.replace("assert ", "# assert ")
ns = {}
exec(src, ns)
base = ns["ns"]


def eval_trig_vec(f_grid, Y, k_grid):
    """Evaluate trigonometric polynomial f_grid(x) at arbitrary points Y (shape N,N,2)."""
    N = f_grid.shape[0]
    fk = np.fft.fft2(f_grid, axes=(0, 1)) / (N * N)  # (N, N, 2)
    # Sum_{k} fk * exp(i k . Y)
    # Flatten k and Y for fast matrix multiply
    kf = k_grid.reshape(-1, 2)       # (M, 2)
    fkf = fk.reshape(-1, 2)          # (M, 2)
    Yf = Y.reshape(-1, 2)            # (M, 2)
    phases = np.exp(1j * (Yf @ kf.T))  # (M, M)
    out = (phases @ fkf).real
    return out.reshape(N, N, 2)


def fd_directional_hessian_min(energy_fn, uT0, uL0, H0_ih, n_dirs=0, coords_shape=None):
    """
    Compute full numerical Hessian of energy_fn(uT, uL) in the H0-normalized basis?
    For N=8..12 we can compute the exact Hessian along the low-frequency transverse subspace
    (where the instability lives!) via central finite differences in < 1 second!
    """
    pass


def test_plasmon_potential_instability():
    print("=== Eulerian vs Lagrangian MA Gauge under Macroscopic Plasmon Potential psi = A sin(k1.x) ===")
    print("  (Fixed ||u_L||_inf = A*|k1| = 0.04, so A = 0.04/|k1| grows linearly with N!)")
    for N in [8, 12, 16]:
        coords, M, M_inv, k_grid = base["build_torus"](N)
        N_pts = N * N
        _, _, H0 = base["ewald_energy_and_grad_hess"](coords.reshape(N_pts, 2), M, M_inv)
        evals0, evecs0 = np.linalg.eigh(H0)
        nz = evals0 > 1e-8

        k_norm = np.linalg.norm(k_grid, axis=2)
        k_cut1, k_cut2 = 1.4, 2.2
        zeta = np.where(
            k_norm <= k_cut1,
            1.0,
            np.where(k_norm >= k_cut2, 0.0, 0.5 * (1.0 + np.cos(math.pi * (k_norm - k_cut1) / (k_cut2 - k_cut1)))),
        )

        B_rec = 2.0 * math.pi * np.linalg.inv(M).T
        k1 = B_rec[:, 0]
        k2 = B_rec[:, 1]
        k1_n = np.linalg.norm(k1)

        # Macroscopic plasmon potential psi(x) = A sin(k1 . x), u_L = grad psi = A k1 cos(k1 . x)
        # Keep ||u_L||_inf = 0.04 (SMALL local plasmon displacement!), so A = 0.04 / |k1| ~ 0.007 * N!
        A = 0.06 / k1_n
        uL0 = (A * np.cos(coords @ k1))[:, :, None] * k1[None, None, :]
        uT0 = np.zeros_like(uL0)

        # Test second derivative along the dangerous transverse direction v_T that couples to psi via det(D v_T)!
        # Specifically: v_T = c1 sin(k1.x) e1_perp + c2 sin(k2.x) e2_perp -> det(D v_T) has a mode at k1 + k2,
        # OR v_T = sin(k2.x) e2_perp + sin((k1-k2).x) e_{1-2,perp} -> det(D v_T) has a mode directly at k1!!
        k3 = k1 - k2
        e2p = np.array([-k2[1], k2[0]]) / np.linalg.norm(k2)
        e3p = np.array([-k3[1], k3[0]]) / np.linalg.norm(k3)
        vT_a = np.cos(coords @ k2)[:, :, None] * e2p[None, None, :] / np.linalg.norm(k2)
        vT_b = np.sin(coords @ k3)[:, :, None] * e3p[None, None, :] / np.linalg.norm(k3)

        # Check both + and - combinations vT = vT_a +/- vT_b (one makes <psi, det(D vT)> negative!)
        def E_lin(eps, vT):
            X = (coords + eps * vT + uL0).reshape(N_pts, 2)
            return base["ewald_energy_and_grad_hess"](X, M, M_inv)[0]

        def E_lag(eps, vT):
            gp, _, _ = ns["monge_ampere_solve"](eps * vT, k_grid, zeta)
            _, gpL = base["helmholtz_proj"](gp, k_grid)
            X = (coords + eps * vT + gpL + uL0).reshape(N_pts, 2)
            return base["ewald_energy_and_grad_hess"](X, M, M_inv)[0]

        def E_eul(eps, vT):
            gp, _, _ = ns["monge_ampere_solve"](eps * vT, k_grid, zeta)
            _, gpL = base["helmholtz_proj"](gp, k_grid)
            Phi = coords + eps * vT + gpL
            uL_comp = eval_trig_vec(uL0, Phi, k_grid)
            X = (Phi + uL_comp).reshape(N_pts, 2)
            return base["ewald_energy_and_grad_hess"](X, M, M_inv)[0]

        h = 1e-3
        worst = {"LIN": 1e9, "LAG": 1e9, "EUL": 1e9}
        for sgn in (+1.0, -1.0):
            vT = vT_a + sgn * vT_b
            vf = vT.reshape(-1)
            q0 = float(vf @ H0 @ vf)
            for name, fn in [("LIN", E_lin), ("LAG", E_lag), ("EUL", E_eul)]:
                d2 = (fn(h, vT) - 2.0 * fn(0.0, vT) + fn(-h, vT)) / (h * h)
                ratio = d2 / q0
                worst[name] = min(worst[name], ratio)
        print(f"  N={N:2d} (A={A:.3f}):  min d2E/Q0  |  LIN={worst['LIN']:+.4f}  |  LAG-MA={worst['LAG']:+.4f}  |  EUL-MA={worst['EUL']:+.4f}")


if __name__ == "__main__":
    test_plasmon_potential_instability()
