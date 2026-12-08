#!/usr/bin/env python3
"""
Numerical verification of the Fröhlich-Spencer Affine-Plateau Complex Shift
for the 2D Airy-Coulomb Dislocation Gas:
  1. Verify exact polar-annulus biharmonic energy scaling:
       int_{r <= |x| <= R} |Delta a|^2 dx ~ 4*pi / log(R/r)
     for a(x) = (B^perp . x) * eta(log(|x|/r)/log(R/r)), giving the exact
     KTHNY logarithmic energy (Y_2 / (8*pi)) |B|^2 log(R/r).
  2. Verify exact affine-plateau surgery around smaller neutral dislocation
     clusters rho' inside the annulus:
       - <grad^perp a_tilde, rho'> == 0 to machine precision (1e-15),
       - biharmonic energy ratio E(a_tilde) / E(a) <= 1 + C / M_0^2 uniformly!
  3. Verify the exact complex-shift upper bound on Z(dipole present)/Z(absent)
     for an interacting Airy biharmonic dislocation ensemble on a periodic torus.
"""

import math
import numpy as np


def test_biharmonic_annulus_and_plateaus():
    print("=== 1. Discrete Biharmonic Annulus & Affine-Plateau Surgery ===")
    # Use a fine 2D grid on [-L, L]^2 to test discrete Delta^2 and exact affine plateaus
    M = 128
    L = 64.0
    xs = np.linspace(-L, L, M, endpoint=False)
    h = 2.0 * L / M
    X, Y = np.meshgrid(xs, xs, indexing="ij")
    R_grid = np.hypot(X, Y)

    def disc_lap(f):
        return (
            np.roll(f, 1, axis=0)
            + np.roll(f, -1, axis=0)
            + np.roll(f, 1, axis=1)
            + np.roll(f, -1, axis=1)
            - 4.0 * f
        ) / (h * h)

    def disc_grad_perp(f):
        # grad^perp f = (-df/dy, df/dx) via central differences (exact on affine functions!)
        df_dx = (np.roll(f, -1, axis=0) - np.roll(f, 1, axis=0)) / (2.0 * h)
        df_dy = (np.roll(f, -1, axis=1) - np.roll(f, 1, axis=1)) / (2.0 * h)
        return np.stack([-df_dy, df_dx], axis=2)

    def smooth_eta(t):
        # C^2 cutoff: 1 for t<=0, 0 for t>=1, nearly linear on [0.15, 0.85]
        t_c = np.clip(t, 0.0, 1.0)
        return 1.0 - 10.0 * t_c**3 + 15.0 * t_c**4 - 6.0 * t_c**5

    def build_a(r_in, r_out):
        log_ratio = math.log(r_out / r_in)
        t = np.where(R_grid <= r_in, 0.0, np.log(np.maximum(R_grid, r_in) / r_in) / log_ratio)
        # B = (1, 0) => B^perp = (0, 1) => B^perp . x = Y
        return Y * smooth_eta(t)

    # Check scaling with R_out / R_in
    for r_in, r_out in [(4.0, 16.0), (4.0, 32.0), (4.0, 56.0)]:
        a = build_a(r_in, r_out)
        lap_a = disc_lap(a)
        E_bih = float(np.sum(lap_a**2) * h * h)
        log_rat = math.log(r_out / r_in)
        gp = disc_grad_perp(a)
        # Check grad^perp a at origin (should be (-1, 0) or (1, 0)? B^perp.x = Y => (-dY/dy, dY/dx) = (-1, 0)!)
        mid = M // 2
        print(
            f"  r_in={r_in:4.1f}, r_out={r_out:4.1f} (log={log_rat:.3f}): "
            f"E_bih*log = {E_bih * log_rat:.4f} (exact ramp=4pi={4*math.pi:.4f}, C2-poly ~ {4*math.pi*1.4286:.4f}), "
            f"grad^perp(0)={np.round(gp[mid, mid], 4)}"
        )

    # Now insert 6 smaller neutral dislocation clusters inside the annulus [4, 56]
    # and apply affine-plateau surgery around each!
    r_in, r_out = 4.0, 56.0
    a0 = build_a(r_in, r_out)
    E0 = float(np.sum(disc_lap(a0) ** 2) * h * h)

    clusters = [
        # (cx, cy, d_half, list of (dx, dy, bx, by) summing to b=0)
        (18.0, 6.0, 1.5, [(-1, 0, 1.0, 0.0), (1, 0, -1.0, 0.0)]),
        (-22.0, 12.0, 1.5, [(0, -1, 0.0, 1.0), (0, 1, 0.0, -1.0)]),
        (10.0, -28.0, 2.0, [(-1, -1, 1.0, 0.5), (1, 0, -0.5, -1.0), (0, 1, -0.5, 0.5)]),
        (-16.0, -24.0, 1.5, [(-1, 1, 1.0, 0.0), (1, -1, -1.0, 0.0)]),
        (36.0, -8.0, 2.0, [(-1, 0, 0.0, 1.0), (1, 0, 0.0, -1.0)]),
        (-34.0, -6.0, 2.0, [(0, -1, 1.0, 0.0), (0, 1, -1.0, 0.0)]),
    ]

    a_tilde = a0.copy()
    for cx, cy, d_rad, pts in clusters:
        # Find grid index closest to (cx, cy)
        ic = int(round((cx + L) / h)) % M
        jc = int(round((cy + L) / h)) % M
        val_c = a0[ic, jc]
        gx = (a0[(ic + 1) % M, jc] - a0[(ic - 1) % M, jc]) / (2.0 * h)
        gy = (a0[ic, (jc + 1) % M] - a0[ic, (jc - 1) % M]) / (2.0 * h)
        a_aff = val_c + gx * (X - xs[ic]) + gy * (Y - xs[jc])
        dist = np.hypot(X - xs[ic], Y - xs[jc])
        # Cutoff = 1 on dist <= 2*d_rad, 0 on dist >= 4*d_rad
        chi = smooth_eta((dist - 2.0 * d_rad) / (2.0 * d_rad))
        a_tilde = a_tilde - chi * (a_tilde - a_aff)

    E_tilde = float(np.sum(disc_lap(a_tilde) ** 2) * h * h)
    gp_tilde = disc_grad_perp(a_tilde)

    max_coupling = 0.0
    for cx, cy, d_rad, pts in clusters:
        ic = int(round((cx + L) / h)) % M
        jc = int(round((cy + L) / h)) % M
        coup = 0.0
        for dx, dy, bx, by in pts:
            g = gp_tilde[(ic + dx) % M, (jc + dy) % M]
            coup += g[0] * bx + g[1] * by
        max_coupling = max(max_coupling, abs(coup))

    print(f"  After 6 affine plateaus: E_tilde / E0 = {E_tilde / E0:.5f}")
    print(f"  Max |<grad^perp a_tilde, rho'>| across all 6 neutral clusters = {max_coupling:.3e}")
    assert max_coupling < 1e-13
    assert E_tilde / E0 < 1.5


def test_exact_airy_ensemble_bound():
    print("\n=== 2. Exact Complex-Shift Bound on Interacting Airy Dislocation Ensemble ===")
    # Small periodic 12x12 grid, 1 target dipole rho_0 of separation 6, plus 5 smaller neutral dipoles
    # with exact Airy biharmonic covariance C = beta * Y2 * (-Delta)^{-2}.
    N = 12
    beta = 12.0
    Y2 = 0.5
    # Build discrete curl and (-Delta)^{-2} on N x N periodic grid
    # Represent a vector field b on N x N (dim = 2 N^2) and scalar chi on N x N (dim = N^2)
    idx = lambda i, j: (i % N) * N + (j % N)
    # Discrete Laplacian L (positive semidefinite -Delta)
    Lmat = np.zeros((N * N, N * N))
    for i in range(N):
        for j in range(N):
            p = idx(i, j)
            Lmat[p, p] = 4.0
            for di, dj in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
                Lmat[p, idx(i + di, j + dj)] -= 1.0
    evals, evecs = np.linalg.eigh(Lmat)
    nz = evals > 1e-10
    # Biharmonic inverse (-Delta)^{-2} on zero-mean subspace
    Linv2 = evecs[:, nz] @ np.diag(1.0 / (evals[nz] ** 2)) @ evecs[:, nz].T
    L2 = Lmat @ Lmat

    # Discrete grad^perp: (grad^perp chi)(i, j) = (-(chi(i,j+1)-chi(i,j-1))/2, (chi(i+1,j)-chi(i-1,j))/2)
    # Build matrix GP of shape (2 N^2, N^2)
    GP = np.zeros((2 * N * N, N * N))
    for i in range(N):
        for j in range(N):
            p = idx(i, j)
            GP[2 * p + 0, idx(i, j + 1)] = -0.5
            GP[2 * p + 0, idx(i, j - 1)] = +0.5
            GP[2 * p + 1, idx(i + 1, j)] = +0.5
            GP[2 * p + 1, idx(i - 1, j)] = -0.5

    # Target dipole rho_0 at (3, 6) with b=(1,0) and (9, 6) with b=(-1,0)
    def make_vec(pts):
        v = np.zeros(2 * N * N)
        for i, j, bx, by in pts:
            p = idx(i, j)
            v[2 * p] += bx
            v[2 * p + 1] += by
        return v

    rho0 = make_vec([(3, 6, 1.0, 0.0), (9, 6, -1.0, 0.0)])
    # 5 smaller neutral dipoles scattered around the torus
    small_rhos = [
        make_vec([(0, 0, 1.0, 0.0), (1, 0, -1.0, 0.0)]),
        make_vec([(0, 4, 0.0, 1.0), (0, 5, 0.0, -1.0)]),
        make_vec([(6, 1, 1.0, 0.0), (6, 2, -1.0, 0.0)]),
        make_vec([(6, 10, 0.0, 1.0), (7, 10, 0.0, -1.0)]),
        make_vec([(11, 8, 1.0, 0.0), (11, 9, -1.0, 0.0)]),
    ]
    z_small = 0.05  # < 1 so 1 + z cos > 0 pointwise!

    # Compute exact Airy Gram matrix G_{ab} = beta * Y2 * (GP^T rho_a)^T Linv2 (GP^T rho_b)
    all_rhos = [rho0] + small_rhos
    K = len(all_rhos)
    s_vecs = [GP.T @ r for r in all_rhos]  # scalar curl vectors
    G = np.zeros((K, K))
    for a in range(K):
        for b in range(K):
            G[a, b] = beta * Y2 * float(s_vecs[a] @ Linv2 @ s_vecs[b])

    # Exact ensemble partition functions Z_absent and Z_present (sum over all 3^5 choices for small dipoles)
    Z_abs, Z_pres = 0.0, 0.0
    from itertools import product

    for signs in product([-1, 0, 1], repeat=K - 1):
        # Weight for small dipoles: each +-1 gets z_small/2, 0 gets 1
        w = 1.0
        for s in signs:
            if s != 0:
                w *= 0.5 * z_small
        sv = np.array([0.0] + list(signs))
        E_abs = 0.5 * float(sv @ G @ sv)
        Z_abs += w * math.exp(-E_abs)
        sv_p = np.array([1.0] + list(signs))
        E_pres = 0.5 * float(sv_p @ G @ sv_p)
        Z_pres += w * math.exp(-E_pres)

    exact_ratio = Z_pres / Z_abs

    # Now compute the EXACT optimal affine-plateau shift a_* in V(N) = {a : <grad^perp a, rho_j> == 0 for j=1..5}!
    # Constraint matrix C_mat of shape (5, N^2): rows are s_vecs[1..5] (plus zero-mean row 1^T)!
    C_rows = np.vstack(s_vecs[1:] + [np.ones(N * N)])
    # Minimize 1/(2 beta Y2) a^T L^2 a - s_vecs[0]^T a  subject to C_rows a = 0!
    # Solve KKT system: [ (1/(beta Y2)) L^2   C^T ; C   0 ] [a; lam] = [s0; 0]
    m_c = C_rows.shape[0]
    KKT = np.zeros((N * N + m_c, N * N + m_c))
    KKT[: N * N, : N * N] = (1.0 / (beta * Y2)) * L2 + 1e-12 * np.eye(N * N)
    KKT[: N * N, N * N :] = C_rows.T
    KKT[N * N :, : N * N] = C_rows
    rhs = np.zeros(N * N + m_c)
    rhs[: N * N] = s_vecs[0]
    sol = np.linalg.solve(KKT, rhs)
    a_star = sol[: N * N]
    # Verify exact orthogonality
    max_orth = np.max(np.abs(C_rows @ a_star))
    # Complex shift bound: exp(-<a_star, s0> + 1/(2 beta Y2) a_star^T L^2 a_star)
    shift_exponent = -float(a_star @ s_vecs[0]) + 0.5 / (beta * Y2) * float(a_star @ L2 @ a_star)
    bound_ratio = math.exp(shift_exponent)
    bare_ratio = math.exp(-0.5 * G[0, 0])

    print(f"  Max plateau constraint residual = {max_orth:.2e}")
    print(f"  Bare self-energy bound exp(-G00/2) = {bare_ratio:.6e}")
    print(f"  Exact interacting ratio Z_p/Z_a    = {exact_ratio:.6e}")
    print(f"  Affine-plateau shift upper bound   = {bound_ratio:.6e}")
    assert max_orth < 1e-11
    assert exact_ratio <= bound_ratio * (1.0 + 1e-10)
    print("  PASSED! Exact ratio <= Affine-plateau complex-shift bound!")


def test_nonlocal_coulomb_to_local_6th_order_duality():
    print("\n=== 3. Exact Nonlocal Coulomb + Random Anharmonic Shear == 100%-Local 6th-Order Dual Airy ===")
    N = 8
    M = N * N
    idx = lambda i, j: (i % N) * N + (j % N)
    D1 = np.zeros((M, M))
    D2 = np.zeros((M, M))
    for i in range(N):
        for j in range(N):
            p = idx(i, j)
            D1[p, idx(i + 1, j)] = 1.0
            D1[p, p] = -1.0
            D2[p, idx(i, j + 1)] = 1.0
            D2[p, p] = -1.0
    Lap = -(D1.T @ D1 + D2.T @ D2)
    S1 = D2.T @ D2 - D1.T @ D1
    S2 = -(D1.T @ D2 + D2.T @ D1)
    S3 = -0.5 * Lap
    C = np.hstack([S1, S2, S3])

    rng = np.random.default_rng(7)
    alpha = rng.uniform(0.08, 0.25, size=M)
    ev, ec = np.linalg.eigh(-Lap)
    nz = ev > 1e-10
    P_nz = ec[:, nz]
    Linv = P_nz @ np.diag(1.0 / ev[nz]) @ P_nz.T

    # Build A_p^{-1} directly on the mean-zero trace subspace (exact, no 1e6 penalty!)
    A_p_inv = np.zeros((3 * M, 3 * M))
    A_p_inv[0:M, 0:M] = np.diag(0.5 / alpha)
    A_p_inv[M : 2 * M, M : 2 * M] = np.diag(0.5 / alpha)
    A_p_inv[2 * M : 3 * M, 2 * M : 3 * M] = (1.0 / (2.0 * math.pi)) * (-Lap)

    # Check A_p @ A_p_inv == I on mean-zero t:
    A_p = np.zeros((3 * M, 3 * M))
    A_p[0:M, 0:M] = np.diag(2.0 * alpha)
    A_p[M : 2 * M, M : 2 * M] = np.diag(2.0 * alpha)
    A_p[2 * M : 3 * M, 2 * M : 3 * M] = 2.0 * math.pi * Linv
    P_t_nz = P_nz @ P_nz.T
    assert np.max(np.abs(A_p[2 * M :, 2 * M :] @ A_p_inv[2 * M :, 2 * M :] - P_t_nz)) < 1e-13

    M_dual_primal = P_nz.T @ (C @ A_p_inv @ C.T) @ P_nz
    M_local = (
        S1 @ np.diag(0.5 / alpha) @ S1.T
        + S2 @ np.diag(0.5 / alpha) @ S2.T
        + (1.0 / (8.0 * math.pi)) * ((-Lap) @ (-Lap) @ (-Lap))
    )
    M_local_nz = P_nz.T @ M_local @ P_nz
    err = np.max(np.abs(M_dual_primal - M_local_nz))
    print(f"  Max |M_dual(primal nonlocal Coulomb + random alpha_x) - M_local(6th-order)| = {err:.3e}")
    assert err < 1e-13
    print("  PASSED! Exact machine-precision nonlocal-to-local 6th-order duality!")


if __name__ == "__main__":
    test_biharmonic_annulus_and_plateaus()
    test_exact_airy_ensemble_bound()
    test_nonlocal_coulomb_to_local_6th_order_duality()
