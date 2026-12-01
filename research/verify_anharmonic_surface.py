#!/usr/bin/env python3
"""Numerical verification for Theorems 9.1 and 9.2 of melting.tex:
1. Exact trace-class gradient covariance deficit tr(Delta C_Omega) / |dOmega| on L x L rhombi.
2. Exact O(|dOmega|) quartic anharmonic expectation excess E_Omega[R_4] - |Omega|*kappa_4.
3. Exact Ewald asymptotics of F(k) and O(eps^6) cancellation of the transverse 3-phonon vertex.
"""

import numpy as np


def build_ewald_hessian(N: int = 64, alpha: float = np.pi, r_cut: int = 6):
    a = (2.0 / np.sqrt(3.0)) ** 0.5
    v1 = np.array([a, 0.0])
    v2 = np.array([0.5 * a, 0.5 * np.sqrt(3.0) * a])
    b1 = np.array([1.0 / a, -1.0 / (np.sqrt(3.0) * a)])
    b2 = np.array([0.0, 2.0 / (np.sqrt(3.0) * a)])

    pts_r = np.array(
        [
            m * v1 + n * v2
            for m in range(-r_cut, r_cut + 1)
            for n in range(-r_cut, r_cut + 1)
            if not (m == 0 and n == 0)
        ]
    )
    r2 = np.sum(pts_r**2, axis=1)
    exp_r = np.exp(-alpha * r2)
    kr_mat = np.array(
        [
            exp_r[i]
            * (
                2.0 * (alpha / r2[i] + 1.0 / r2[i] ** 2) * np.outer(pts_r[i], pts_r[i])
                - np.eye(2) / r2[i]
            )
            for i in range(len(pts_r))
        ]
    )

    pts_g = np.array(
        [
            2.0 * np.pi * (m * b1 + n * b2)
            for m in range(-r_cut, r_cut + 1)
            for n in range(-r_cut, r_cut + 1)
            if not (m == 0 and n == 0)
        ]
    )
    g2 = np.sum(pts_g**2, axis=1)
    sum_g0 = sum(
        2.0 * np.pi * np.outer(pts_g[i], pts_g[i]) / g2[i] * np.exp(-g2[i] / (4.0 * alpha))
        for i in range(len(pts_g))
    )
    pts_g_all = np.vstack([[0.0, 0.0], pts_g])

    d_grid = np.zeros((N, N, 2, 2))
    for m1 in range(N):
        for m2 in range(N):
            if m1 == 0 and m2 == 0:
                continue
            mm1 = m1 if m1 <= N // 2 else m1 - N
            mm2 = m2 if m2 <= N // 2 else m2 - N
            k = (2.0 * np.pi / N) * (mm1 * b1 + mm2 * b2)
            q = pts_g_all + k
            q2 = np.sum(q**2, axis=1)
            wt = 2.0 * np.pi * np.exp(-q2 / (4.0 * alpha)) / q2
            d_rec = np.einsum("p,pa,pb->ab", wt, q, q) - sum_g0
            d_real = np.einsum("p,pab->ab", 1.0 - np.cos(pts_r @ k), kr_mat)
            d_grid[m1, m2] = d_rec + d_real

    h_real = np.real(np.fft.ifft2(d_grid, axes=(0, 1)))
    c_grid = np.zeros_like(d_grid)
    for m1 in range(N):
        for m2 in range(N):
            if m1 == 0 and m2 == 0:
                continue
            c_grid[m1, m2] = np.linalg.inv(d_grid[m1, m2])
    c_real = np.real(np.fft.ifft2(c_grid, axes=(0, 1)))
    return a, v1, v2, d_grid, h_real, c_real


def complex_sq(mat: np.ndarray) -> complex:
    return (mat[0, 0] - mat[1, 1]) + 2.0j * mat[0, 1]


def verify_covariance_and_quartic():
    N = 64
    a, v1, v2, d_grid, h_real, c_real = build_ewald_hessian(N=N)
    traces = d_grid[:, :, 0, 0] + d_grid[:, :, 1, 1]
    traces[0, 0] = 2.0 * np.pi
    print(f"T_{N} max |tr D(k) - 2pi| = {np.max(np.abs(traces - 2.0 * np.pi)):.2e}")

    v_steps = [(1, 0), (0, 1), (-1, 1)]
    bulk_bond_tr = sum(
        np.trace(2.0 * c_real[0, 0] - c_real[dm1 % N, dm2 % N] - c_real[(-dm1) % N, (-dm2) % N])
        for dm1, dm2 in v_steps
    )
    print(f"Bulk nearest-neighbor bond trace per site = {bulk_bond_tr:.6f}")

    # Exact bulk kappa_4 on T_64
    kappa4_full = 0.0
    for dm1 in range(-N // 2 + 1, N // 2 + 1):
        for dm2 in range(-N // 2 + 1, N // 2 + 1):
            if dm1 == 0 and dm2 == 0:
                continue
            r_vec = dm1 * v1 + dm2 * v2
            r_c = r_vec[0] + 1.0j * r_vec[1]
            m_diff = 2.0 * c_real[0, 0] - c_real[dm1 % N, dm2 % N] - c_real[(-dm1) % N, (-dm2) % N]
            kappa4_full += (3.0 / 8.0) * np.real((complex_sq(m_diff) ** 2) / (r_c**4))
    print(f"Bulk quartic anharmonic coefficient kappa_4 (T_{N}) = {kappa4_full:.6f}")

    # Cutoff 16 for fast finite-domain check
    cut = 16
    offsets = [
        (dm1, dm2, (dm1 * v1 + dm2 * v2)[0] + 1.0j * (dm1 * v1 + dm2 * v2)[1])
        for dm1 in range(-cut, cut + 1)
        for dm2 in range(-cut, cut + 1)
        if not (dm1 == 0 and dm2 == 0)
    ]
    kappa4_cut = sum(
        (3.0 / 8.0)
        * np.real(
            (
                complex_sq(
                    2.0 * c_real[0, 0] - c_real[dm1 % N, dm2 % N] - c_real[(-dm1) % N, (-dm2) % N]
                )
                ** 2
            )
            / (rc**4)
        )
        for dm1, dm2, rc in offsets
    )
    print(f"Bulk kappa_4 (cutoff {cut}) = {kappa4_cut:.6f} (tail = {abs(kappa4_full - kappa4_cut):.2e})")

    print("\nL  | |dOmega| | tr(Delta C)/|dOmega| | (E[R4]-|Om|k4)/|dOmega|")
    for L in [4, 6, 8, 10, 12, 16]:
        sites = [(i, j) for i in range(L) for j in range(L)]
        M = len(sites)
        h_om = np.zeros((2 * M, 2 * M))
        for a_idx, (i1, j1) in enumerate(sites):
            for b_idx, (i2, j2) in enumerate(sites):
                h_om[2 * a_idx : 2 * a_idx + 2, 2 * b_idx : 2 * b_idx + 2] = h_real[
                    (i1 - i2) % N, (j1 - j2) % N
                ]
        c_om = np.linalg.inv(h_om)
        site_map = {s: idx for idx, s in enumerate(sites)}

        tr_om_int = 0.0
        n_int_bonds = 0
        for a_idx, (i, j) in enumerate(sites):
            for dm1, dm2 in v_steps:
                nb = (i + dm1, j + dm2)
                if nb in site_map:
                    b_idx = site_map[nb]
                    block = (
                        c_om[2 * a_idx : 2 * a_idx + 2, 2 * a_idx : 2 * a_idx + 2]
                        + c_om[2 * b_idx : 2 * b_idx + 2, 2 * b_idx : 2 * b_idx + 2]
                        - c_om[2 * a_idx : 2 * a_idx + 2, 2 * b_idx : 2 * b_idx + 2]
                        - c_om[2 * b_idx : 2 * b_idx + 2, 2 * a_idx : 2 * a_idx + 2]
                    )
                    tr_om_int += np.trace(block)
                    n_int_bonds += 1
        delta_tr = n_int_bonds * (bulk_bond_tr / 3.0) - tr_om_int

        val_r4 = 0.0
        for a_idx, (i, j) in enumerate(sites):
            cxx = c_om[2 * a_idx : 2 * a_idx + 2, 2 * a_idx : 2 * a_idx + 2]
            for dm1, dm2, rc in offsets:
                nb = (i + dm1, j + dm2)
                if nb in site_map:
                    b_idx = site_map[nb]
                    cyy = c_om[2 * b_idx : 2 * b_idx + 2, 2 * b_idx : 2 * b_idx + 2]
                    cxy = c_om[2 * a_idx : 2 * a_idx + 2, 2 * b_idx : 2 * b_idx + 2]
                    mdiff = cxx + cyy - cxy - cxy.T
                    val_r4 += (3.0 / 8.0) * np.real((complex_sq(mdiff) ** 2) / (rc**4))
                else:
                    val_r4 += (3.0 / 4.0) * np.real((complex_sq(cxx) ** 2) / (rc**4))
        excess_r4 = val_r4 - M * kappa4_cut
        perim = 4 * L - 4
        print(f"{L:2d} | {perim:8d} | {delta_tr / perim:20.6f} | {excess_r4 / perim:23.6f}")


def verify_cubic_cancellation():
    a = (2.0 / np.sqrt(3.0)) ** 0.5
    w = np.exp(1.0j * np.pi / 3.0)
    r_cut = 8
    pts_r = np.array(
        [
            a * (m + n * w)
            for m in range(-r_cut, r_cut + 1)
            for n in range(-r_cut, r_cut + 1)
            if not (m == 0 and n == 0)
        ]
    )
    pts_g = np.array(
        [0.0j]
        + [
            2.0 * np.pi * 1.0j * a * (m + n * w)
            for m in range(-r_cut, r_cut + 1)
            for n in range(-r_cut, r_cut + 1)
            if not (m == 0 and n == 0)
        ]
    )

    def f_ewald(k: complex, alpha: float = np.pi) -> complex:
        r2 = np.abs(pts_r) ** 2
        kr = np.real(np.conj(k) * pts_r)
        real_sum = np.sum(
            np.sin(kr)
            * 0.5
            * np.exp(-alpha * r2)
            * (alpha**2 / r2 + 2.0 * alpha / r2**2 + 2.0 / r2**3)
            * np.conj(pts_r) ** 3
        )
        q = pts_g - k
        q2 = np.abs(q) ** 2
        recip_sum = (np.pi / 4.0) * np.sum((np.conj(q) ** 2 / q) * np.exp(-q2 / (4.0 * alpha)))
        return real_sum + recip_sum

    k_test = 0.23 + 0.41j
    diff_alpha = abs(f_ewald(k_test, np.pi) - f_ewald(k_test, 2.0 * np.pi))
    print(f"\nEwald F(k) alpha-invariance diff = {diff_alpha:.2e}")

    p1 = 1.0 + 0.3j
    p2 = -0.4 + 0.9j
    p3 = -(p1 + p2)
    print("eps    | Im(-k1 k2 k3 W3) [~eps^4] | Re(-k1 k2 k3 W3) [~eps^6]")
    for eps in [0.2, 0.1, 0.05, 0.025]:
        k1, k2, k3 = eps * p1, eps * p2, eps * p3
        w3 = -2.0j * (f_ewald(k1) + f_ewald(k2) + f_ewald(k3))
        z = -k1 * k2 * k3 * w3
        print(f"{eps:.4f} | {np.imag(z):+26.4e} | {np.real(z):+26.4e}")


def verify_cubic_variance_surface(N: int = 32, nsamp: int = 40000):
    a, v1, v2, _, h_real, _ = build_ewald_hessian(N=N)
    rng = np.random.default_rng(123)
    rows = []
    print("\nL  | |Om| | |dOm| |   Var(R3)/2      | Var(R3)/(2|Om|)")
    for L in [4, 6, 8, 10, 12]:
        sites = [(i, j) for i in range(L) for j in range(L)]
        M = len(sites)
        h_om = np.zeros((2 * M, 2 * M))
        coords = np.zeros(M, dtype=np.complex128)
        for a_idx, (i1, j1) in enumerate(sites):
            p = i1 * v1 + j1 * v2
            coords[a_idx] = p[0] + 1.0j * p[1]
            for b_idx, (i2, j2) in enumerate(sites):
                h_om[2 * a_idx : 2 * a_idx + 2, 2 * b_idx : 2 * b_idx + 2] = h_real[
                    (i1 - i2) % N, (j1 - j2) % N
                ]
        c_om = np.linalg.inv(h_om)
        l_chol = np.linalg.cholesky(c_om)
        diff = coords[:, None] - coords[None, :]
        np.fill_diagonal(diff, 1.0)
        k3 = 1.0 / (diff**3)
        np.fill_diagonal(k3, 0.0)

        sq_sum = 0.0
        sq_sq_sum = 0.0
        chunk = 4000
        for _ in range(nsamp // chunk):
            z = rng.standard_normal((2 * M, chunk))
            u = l_chol @ z
            vc = u[0::2, :] + 1.0j * u[1::2, :]
            r3 = -np.real(np.sum((vc**2) * (k3 @ vc), axis=0))
            sq_sum += np.sum(r3**2)
            sq_sq_sum += np.sum(r3**4)
        v_est = 0.5 * sq_sum / nsamp
        se = 0.5 * np.sqrt((sq_sq_sum / nsamp - (sq_sum / nsamp) ** 2) / nsamp)
        rows.append((L, M, 4 * L - 4, v_est, se))
        print(f"{L:2d} | {M:4d} | {4*L-4:5d} | {v_est:8.3f} +- {se:5.3f} | {v_est / M:15.5f}")

    ms = np.array([r[1] for r in rows[1:]])
    ps = np.array([r[2] for r in rows[1:]])
    vs = np.array([r[3] for r in rows[1:]])
    coef, *_ = np.linalg.lstsq(np.column_stack([ms, ps]), vs, rcond=None)
    print(f"Fit (L>=6): Var(R3)/2 = {coef[0]:.4f}*|Omega| + {coef[1]:.4f}*|dOmega|")


if __name__ == "__main__":
    verify_covariance_and_quartic()
    verify_cubic_cancellation()
    verify_cubic_variance_surface()
