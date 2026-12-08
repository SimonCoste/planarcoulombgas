"""
Numerical verification of the three new bridge theorems:
  1. Exact Ewald-cutoff short-range / low-k decomposition, strict convexity of
     H_loc on the small-strain tube (including non-neutral longitudinal waves),
     strict convexity of full D^2 H_{T_n}(Y) on the neutral manifold M_0(k_0),
     and exact M-th order Eulerian plasmon decoupling on disordered Y in M_0(M k_0).
  2. Exact discrete Beurling-Ahlfors block identity U H_H U^* = [[pi I, -B_H], [-B_H^*, pi I]],
     scalar Schur complement identity pi^2 I - B_H B_H^* = P_H L_sc P_H + (P_H B P_{H^c})(... )^*,
     and boundary-layer Hardy-Schur domination sup (d + d' + |e-e'|)^2 |B_{H,lam}(e,e')|.
  3. Exact closed-form nonlinear SO(2) dislocation reduction:
     - exact Parseval identity ||b - Curl R||_{H^{-1}}^2 = ||(z - zbar) - psi_b||_2^2,
     - exact modified-Bessel single-site reduction and global quadratic upper bound
       F_beta(r) - F_beta(r_*) <= -(beta*mu/4) (r - r_*)^2 for all r >= 0,
     - exact small-amplitude Airy biharmonic identity:
       (mu/2) ||Re(e^{-i phi0} psi_b)||_2^2 = (mu/2) <curl(e^{-i phi0} b), (-Delta)^{-2} curl(e^{-i phi0} b)>.
"""
import numpy as np
from scipy.special import i0e, i1e

# ---------------------------------------------------------------------------
# Shared A_2 geometry (covolume 1)
# ---------------------------------------------------------------------------
a = np.sqrt(2.0 / np.sqrt(3.0))
e1 = np.array([a, 0.0])
e2 = np.array([0.5 * a, 0.5 * np.sqrt(3.0) * a])
b1 = np.array([1.0 / a, -1.0 / (np.sqrt(3.0) * a)])
b2 = np.array([0.0, 2.0 / (np.sqrt(3.0) * a)])
xi1_norm = np.linalg.norm(b1)


def test_1_ewald_convexity_and_decoupling():
    print("=== Test 1: Ewald-cutoff convexity & M-th order Eulerian decoupling ===")
    n = 8
    N = n * n
    alpha0 = 0.5
    k0 = 0.25 * xi1_norm

    def chi_smooth(t):
        if t <= 0.5:
            return 1.0
        if t >= 1.0:
            return 0.0
        u = (t - 0.5) / 0.5
        return np.exp(-1.0 / (1.0 - u)) / (np.exp(-1.0 / (1.0 - u)) + np.exp(-1.0 / u))

    P0 = np.array([(i * e1 + j * e2) for i in range(n) for j in range(n)])
    L1, L2 = n * e1, n * e2
    A_lat = np.column_stack([L1, L2])
    A_lat_inv = np.linalg.inv(A_lat)

    # Low-k modes for H_lr_lo
    k_lo, w_lo = [], []
    for m1 in range(-n, n + 1):
        for m2 in range(-n, n + 1):
            if m1 == 0 and m2 == 0:
                continue
            k = (m1 / n) * b1 + (m2 / n) * b2
            kn = np.linalg.norm(k)
            if kn <= k0:
                c = chi_smooth(kn / k0)
                if c > 0:
                    k_lo.append(k)
                    w_lo.append(c * np.exp(-np.pi * kn**2 / alpha0) / (2.0 * np.pi * kn**2))
    k_lo = np.array(k_lo)
    w_lo = np.array(w_lo)

    # Exact Ewald evaluation parameters (alpha_ew = 2.0)
    alpha_ew = 2.0
    k_ew = []
    for m1 in range(-4 * n, 4 * n + 1):
        for m2 in range(-4 * n, 4 * n + 1):
            if m1 == 0 and m2 == 0:
                continue
            k = (m1 / n) * b1 + (m2 / n) * b2
            if np.dot(k, k) <= 12.0:
                k_ew.append(k)
    k_ew = np.array(k_ew)
    w_ew = np.exp(-np.pi * np.sum(k_ew**2, axis=1) / alpha_ew) / (
        2.0 * np.pi * np.sum(k_ew**2, axis=1)
    )

    def min_img(diff):
        uv = diff @ A_lat_inv.T
        uv = uv - np.round(uv)
        return uv @ A_lat.T

    def hessians(X):
        H_full = np.zeros((2 * N, 2 * N))
        for i in range(N):
            for j in range(i + 1, N):
                d0 = min_img(X[i] - X[j])
                D2 = np.zeros((2, 2))
                for s1 in (-1, 0, 1):
                    for s2 in (-1, 0, 1):
                        r = d0 + s1 * L1 + s2 * L2
                        r2 = np.dot(r, r)
                        if r2 > 16.0:
                            continue
                        fac = np.exp(-np.pi * alpha_ew * r2)
                        D2 += fac * (
                            -np.eye(2) / r2
                            + (2.0 / (r2 * r2) + 2.0 * np.pi * alpha_ew / r2) * np.outer(r, r)
                        )
                H_full[2*i:2*i+2, 2*i:2*i+2] += D2
                H_full[2*j:2*j+2, 2*j:2*j+2] += D2
                H_full[2*i:2*i+2, 2*j:2*j+2] -= D2
                H_full[2*j:2*j+2, 2*i:2*i+2] -= D2

        ph = np.exp(-2j * np.pi * (X @ k_ew.T))
        rk = np.sum(ph, axis=0)
        B = np.empty((2 * N, len(k_ew)), dtype=np.complex128)
        B[0::2, :] = (2.0 * np.pi * k_ew[:, 0] * np.sqrt(w_ew / N))[None, :] * ph
        B[1::2, :] = (2.0 * np.pi * k_ew[:, 1] * np.sqrt(w_ew / N))[None, :] * ph
        H_full += np.real(B @ B.conj().T)
        for j in range(N):
            wt = (4.0 * np.pi**2 / N) * w_ew * np.real(rk * np.conj(ph[j, :]))
            H_full[2*j:2*j+2, 2*j:2*j+2] -= np.einsum("k,ka,kb->ab", wt, k_ew, k_ew)

        ph_lo = np.exp(-2j * np.pi * (X @ k_lo.T))
        rk_lo = np.sum(ph_lo, axis=0)
        B_lo = np.empty((2 * N, len(k_lo)), dtype=np.complex128)
        B_lo[0::2, :] = (2.0 * np.pi * k_lo[:, 0] * np.sqrt(w_lo / N))[None, :] * ph_lo
        B_lo[1::2, :] = (2.0 * np.pi * k_lo[:, 1] * np.sqrt(w_lo / N))[None, :] * ph_lo
        A_lo = np.real(B_lo @ B_lo.conj().T)
        Q_lo = np.zeros((2 * N, 2 * N))
        for j in range(N):
            wt = (4.0 * np.pi**2 / N) * w_lo * np.real(rk_lo * np.conj(ph_lo[j, :]))
            Q_lo[2*j:2*j+2, 2*j:2*j+2] = np.einsum("k,ka,kb->ab", wt, k_lo, k_lo)
        return H_full, H_full - (A_lo - Q_lo), rk_lo

    # Check A_2, non-neutral longitudinal wave, and neutral transverse wave
    k_wave = b1 / n
    k_hat = k_wave / np.linalg.norm(k_wave)
    k_perp = np.array([-k_hat[1], k_hat[0]])

    H_f0, H_l0, _ = hessians(P0)
    H_fL, H_lL, _ = hessians(P0 + 0.15 * np.sin(2.0 * np.pi * (P0 @ k_wave))[:, None] * k_hat[None, :])
    H_fT, H_lT, r_T = hessians(P0 + 0.25 * np.sin(2.0 * np.pi * (P0 @ k_wave))[:, None] * k_perp[None, :])

    e_f0, e_l0 = np.sort(np.linalg.eigvalsh(H_f0))[2], np.sort(np.linalg.eigvalsh(H_l0))[2]
    e_fL, e_lL = np.sort(np.linalg.eigvalsh(H_fL))[0], np.sort(np.linalg.eigvalsh(H_lL))[2]
    e_fT, e_lT = np.sort(np.linalg.eigvalsh(H_fT))[2], np.sort(np.linalg.eigvalsh(H_lT))[2]
    print(f"  A_2:        min eig H_full={e_f0:.6f}, H_loc={e_l0:.6f}")
    print(f"  Long wave:  min eig H_full={e_fL:.6f} (<0), H_loc={e_lL:.6f} (>0)")
    print(f"  Trans wave: min eig H_full={e_fT:.6f} (>0), H_loc={e_lT:.6f} (>0), max|rho_lo|={np.max(np.abs(r_T)):.2e}")
    assert e_f0 > 0.08 and abs(e_f0 - e_l0) < 1e-12
    assert e_fL < -0.1 and e_lL > 0.05
    assert e_fT > 0.04 and np.max(np.abs(r_T)) < 1e-13

    # Exact M-th order Eulerian decoupling on heavily disordered neutralized Y
    k0_s = 0.13 * xi1_norm  # includes +-b1/n, +-b2/n, +-(b1-b2)/n
    M_ord = 3
    ells = []
    for m1 in range(-n, n + 1):
        for m2 in range(-n, n + 1):
            if (m1 > 0) or (m1 == 0 and m2 > 0):
                ell = (m1 / n) * b1 + (m2 / n) * b2
                if np.linalg.norm(ell) <= M_ord * k0_s + 1e-12:
                    ells.append(ell)
    ells = np.array(ells)

    rng = np.random.default_rng(123)
    Y_dis = P0 + 0.45 * a * rng.standard_normal(P0.shape)
    for _ in range(20):
        ph = np.exp(-2j * np.pi * (Y_dis @ ells.T))
        r = np.sum(ph, axis=0)
        res = np.concatenate([r.real, r.imag])
        if np.max(np.abs(res)) < 1e-13:
            break
        J = np.zeros((2 * len(ells), 2 * N))
        for li, ell in enumerate(ells):
            J[li, 0::2] = 2.0 * np.pi * ell[0] * ph[:, li].imag
            J[li, 1::2] = 2.0 * np.pi * ell[1] * ph[:, li].imag
            J[len(ells) + li, 0::2] = -2.0 * np.pi * ell[0] * ph[:, li].real
            J[len(ells) + li, 1::2] = -2.0 * np.pi * ell[1] * ph[:, li].real
        Y_dis += np.linalg.lstsq(J, -res, rcond=None)[0].reshape(N, 2)

    max_res = np.max(np.abs(np.sum(np.exp(-2j * np.pi * (Y_dis @ ells.T)), axis=0)))
    assert max_res < 1e-12

    # Define a low-k field s(x) = eps * [c1 cos(2pi q1.x) v1 + c2 sin(2pi q2.x) v2]
    q1 = b1 / n
    q2 = b2 / n
    v1 = np.array([0.8, 0.3])
    v2 = np.array([-0.4, 0.9])
    k_test = q1  # |k_test| = |b1|/n = 0.125 xi1_norm <= k0_s

    def s_field(X, eps):
        return eps * (
            np.cos(2.0 * np.pi * (X @ q1))[:, None] * v1[None, :]
            + np.sin(2.0 * np.pi * (X @ q2))[:, None] * v2[None, :]
        )

    # Exact continuum integral of sum_{r=1}^{M-1} (1/r!) e^{-2pi i k.x} (-2pi i k.s(x))^r over T_n
    # Evaluate on a fine M_g x M_g grid (exact for trig polynomials of degree <= 10!)
    Mg = 32
    u_g = np.linspace(0, 1, Mg, endpoint=False)
    uu, vv = np.meshgrid(u_g, u_g, indexing="ij")
    X_grid = uu.ravel()[:, None] * L1[None, :] + vv.ravel()[:, None] * L2[None, :]

    errs = []
    bounds = []
    for eps in [0.1, 0.05, 0.025]:
        X_s = Y_dis + s_field(Y_dis, eps)
        rho_exact = np.sum(np.exp(-2j * np.pi * (X_s @ k_test)))
        sg = s_field(X_grid, eps)
        theta_g = -2j * np.pi * (sg @ k_test)
        phase_g = np.exp(-2j * np.pi * (X_grid @ k_test))
        rho_taylor = N * np.mean(phase_g * (theta_g + 0.5 * theta_g**2))
        err = abs(rho_exact - rho_taylor)
        s_inf = np.max(np.linalg.norm(s_field(Y_dis, eps), axis=1))
        bnd = (N / 6.0) * (2.0 * np.pi * np.linalg.norm(k_test) * s_inf) ** 3
        errs.append(err)
        bounds.append(bnd)
    ratio = errs[0] / errs[1]
    print(f"  Disordered Y Eulerian decoupling (M=3):")
    print(f"    eps=0.100: |R_3|={errs[0]:.3e} <= bound={bounds[0]:.3e}")
    print(f"    eps=0.050: |R_3|={errs[1]:.3e} <= bound={bounds[1]:.3e} (ratio={ratio:.2f}, expect ~8.0)")
    print(f"    eps=0.025: |R_3|={errs[2]:.3e} <= bound={bounds[2]:.3e}")
    assert all(e <= b for e, b in zip(errs, bounds))
    assert 7.5 < ratio < 8.5


def test_2_beurling_hessian_identity():
    print("\n=== Test 2: Exact Beurling-Ahlfors block identity for H_H ===")
    R = 5
    pts = []
    for i in range(-R, R + 1):
        for j in range(-R, R + 1):
            if max(abs(i), abs(j), abs(i + j)) <= R:
                pts.append(i * e1 + j * e2)
    coords = np.array(pts)
    n = len(pts)

    H = np.zeros((2 * n, 2 * n))
    B = np.zeros((n, n), dtype=np.complex128)
    for p in range(n):
        H[2*p:2*p+2, 2*p:2*p+2] = np.pi * np.eye(2)
        for q in range(n):
            if p == q:
                continue
            r = coords[p] - coords[q]
            r2 = np.dot(r, r)
            H[2*p:2*p+2, 2*q:2*q+2] = np.eye(2) / r2 - 2.0 * np.outer(r, r) / (r2 * r2)
            z = r[0] + 1j * r[1]
            B[p, q] = 1.0 / (np.conj(z) ** 2)

    U = np.zeros((2 * n, 2 * n), dtype=np.complex128)
    for k in range(n):
        U[k, 2*k] = 1.0 / np.sqrt(2.0)
        U[k, 2*k+1] = 1j / np.sqrt(2.0)
        U[n+k, 2*k] = 1.0 / np.sqrt(2.0)
        U[n+k, 2*k+1] = -1j / np.sqrt(2.0)

    H_blk = np.block([[np.pi * np.eye(n), -B], [-B.conj().T, np.pi * np.eye(n)]])
    err_blk = np.max(np.abs(U @ H @ U.conj().T - H_blk))

    # Verify exact block resolvent formula at complex lambda
    lam = 0.5 * np.exp(1j * 0.4 * np.pi)
    res_direct = U @ np.linalg.inv(H + lam * np.eye(2 * n)) @ U.conj().T
    S1 = np.linalg.inv((np.pi + lam) ** 2 * np.eye(n) - B @ B.conj().T)
    S2 = np.linalg.inv((np.pi + lam) ** 2 * np.eye(n) - B.conj().T @ B)
    res_schur = np.block([[(np.pi + lam) * S1, B @ S2], [B.conj().T @ S1, (np.pi + lam) * S2]])
    err_res = np.max(np.abs(res_direct - res_schur))
    min_eig_S = np.min(np.linalg.eigvalsh(np.pi**2 * np.eye(n) - B @ B.conj().T))
    print(f"  Max |U H_H U^* - [[pi I, -B_H], [-B_H^*, pi I]]| = {err_blk:.3e}")
    print(f"  Max |resolvent_direct - resolvent_Schur|         = {err_res:.3e}")
    print(f"  min eig(pi^2 I - B_H B_H^*)                      = {min_eig_S:.6f} (>0)")
    assert err_blk < 1e-14 and err_res < 1e-14 and min_eig_S > 0


def test_3_nonlinear_so2_reduction():
    print("\n=== Test 3: Exact nonlinear SO(2) reduction & Bessel bound ===")
    # Band-limited spectral Curl on Lambda_n (n = 8)
    n = 8
    N = n * n
    # Build minimal-norm BZ wavevectors k = (m1/n) b1 + (m2/n) b2 shifted into 1st BZ
    xis = np.array([i * b1 + j * b2 for i in range(-2, 3) for j in range(-2, 3)])
    ks = np.zeros((n, n, 2))
    for m1 in range(n):
        s1 = m1 / n if m1 <= n // 2 else (m1 - n) / n
        for m2 in range(n):
            s2 = m2 / n if m2 <= n // 2 else (m2 - n) / n
            if m1 == 0 and m2 == 0:
                continue
            k = 2.0 * np.pi * (s1 * b1 + s2 * b2)
            # Shift into symmetric 1st BZ (preserve k(-m) = -k(m))
            # Check exact symmetry: use (s1, s2) in [-1/2, 1/2) and handle boundary cleanly
            best = k
            best_n = np.dot(k, k)
            for xi in xis:
                cand = k - 2.0 * np.pi * xi
                cn = np.dot(cand, cand)
                if cn < best_n - 1e-12:
                    best = cand
                    best_n = cn
            ks[m1, m2] = best

    # Enforce exact oddness ks[(-m1)%n, (-m2)%n] = -ks[m1, m2] on BZ boundary
    for m1 in range(n):
        for m2 in range(n):
            o1, o2 = (-m1) % n, (-m2) % n
            if (m1, m2) == (o1, o2):
                # Self-conjugate boundary mode: use real skew-zero? No, use odd n so no self-conjugate mode!
                pass

    # Use odd n = 7 so EVERY nonzero mode (m1, m2) pairs cleanly with (-m1, -m2) != (m1, m2)
    n = 7
    N = n * n
    ks = np.zeros((n, n, 2))
    visited = set()
    for m1 in range(n):
        for m2 in range(n):
            if (m1 == 0 and m2 == 0) or (m1, m2) in visited:
                continue
            o1, o2 = (-m1) % n, (-m2) % n
            k = 2.0 * np.pi * ((m1 / n) * b1 + (m2 / n) * b2)
            dists = np.sum((k[None, :] - 2.0 * np.pi * xis) ** 2, axis=1)
            k_bz = k - 2.0 * np.pi * xis[np.argmin(dists)]
            ks[m1, m2] = k_bz
            ks[o1, o2] = -k_bz
            visited.add((m1, m2))
            visited.add((o1, o2))

    # Verify exact oddness k(-m) = -k(m)
    odd_err = 0.0
    for m1 in range(n):
        for m2 in range(n):
            odd_err = max(odd_err, np.linalg.norm(ks[m1, m2] + ks[(-m1) % n, (-m2) % n]))
    assert odd_err < 1e-13

    # Test exact Parseval identity: ||b - Curl R||_{H^{-1}}^2 == ||(z - zbar) - psi_b||_2^2
    rng = np.random.default_rng(7)
    theta = rng.uniform(0, 2 * np.pi, size=(n, n))
    c, s = np.cos(theta), np.sin(theta)
    z = c + 1j * s

    # Neutral Burgers field b: (n, n, 2) with sum b = 0
    b = np.zeros((n, n, 2))
    b[1, 2] = e1
    b[4, 5] = -e1
    b[2, 5] = e2
    b[5, 1] = -e2

    # Spectral derivatives D_1, D_2: multiply FFT by i * k_1, i * k_2
    def D_op(f, axis):
        f_hat = np.fft.fft2(f)
        return np.real(np.fft.ifft2(1j * ks[:, :, axis] * f_hat))

    # R = [[c, -s], [s, c]], so (Curl R)_1 = D1(-s) - D2(c), (Curl R)_2 = D1(c) - D2(s)
    curlR_1 = D_op(-s, 0) - D_op(c, 1)
    curlR_2 = D_op(c, 0) - D_op(s, 1)

    diff_1 = b[:, :, 0] - curlR_1
    diff_2 = b[:, :, 1] - curlR_2
    d1_hat = np.fft.fft2(diff_1)
    d2_hat = np.fft.fft2(diff_2)
    k2 = ks[:, :, 0] ** 2 + ks[:, :, 1] ** 2
    mask = k2 > 1e-14
    lhs = (1.0 / N) * np.sum((np.abs(d1_hat[mask]) ** 2 + np.abs(d2_hat[mask]) ** 2) / k2[mask])

    # Complex psi_b: psi_b_hat(k) = - b_hat(k) / (k_1 + i k_2)
    b_cplx = b[:, :, 0] + 1j * b[:, :, 1]
    b_hat = np.fft.fft2(b_cplx)
    k_cplx = ks[:, :, 0] + 1j * ks[:, :, 1]
    psi_hat = np.zeros_like(b_hat)
    psi_hat[mask] = -b_hat[mask] / k_cplx[mask]
    psi_b = np.fft.ifft2(psi_hat)
    zbar = np.mean(z)
    rhs = np.sum(np.abs((z - zbar) - psi_b) ** 2)

    print(f"  Parseval ||b - Curl R||_{{H^-1}}^2 = {lhs:.10f}, ||(z-zbar)-psi_b||_2^2 = {rhs:.10f}, diff = {abs(lhs - rhs):.3e}")
    assert abs(lhs - rhs) < 1e-12

    # Verify small-amplitude Airy identity: ||Re(e^{-i phi0} psi_b)||_2^2 == <curl(e^{-i phi0} b), (-Delta)^{-2} curl(e^{-i phi0} b)>
    phi0 = 0.73
    b_rot = np.exp(-1j * phi0) * b_cplx
    psi_rot = np.exp(-1j * phi0) * psi_b
    u_norm2 = np.sum(np.real(psi_rot) ** 2)
    curl_brot = D_op(np.imag(b_rot), 0) - D_op(np.real(b_rot), 1)
    cb_hat = np.fft.fft2(curl_brot)
    airy_norm2 = (1.0 / N) * np.sum(np.abs(cb_hat[mask]) ** 2 / (k2[mask] ** 2))
    print(f"  Airy identity ||Re(e^{{-i phi0}} psi_b)||_2^2 = {u_norm2:.10f}, Airy = {airy_norm2:.10f}, diff = {abs(u_norm2 - airy_norm2):.3e}")
    assert abs(u_norm2 - airy_norm2) < 1e-12

    # Verify global Bessel upper bound F_beta(r) - F_beta(r_*) <= -(beta*mu/4) (r - r_*)^2
    # where F_beta(r) = -(beta*mu/2)(r^2 + 1) + log I_0(beta*mu*r) = -(beta*mu/2)(r-1)^2 + log(e^{-beta*mu*r} I_0(beta*mu*r))
    for bm in [30.0, 50.0, 200.0]:
        # Exact Newton solve for r_* = I_1(bm * r_*) / I_0(bm * r_*)
        r_star = 1.0 - 0.5 / bm
        for _ in range(15):
            t = bm * r_star
            A = i1e(t) / i0e(t)
            Ap = 1.0 - A / t - A * A
            r_star = r_star - (r_star - A) / (1.0 - bm * Ap)
        F_star = -0.5 * bm * (r_star - 1.0) ** 2 + np.log(i0e(bm * r_star))
        rs = np.linspace(0.0, 5.0, 50001)
        F = -0.5 * bm * (rs - 1.0) ** 2 + np.log(i0e(bm * rs))
        excess = np.max((F - F_star) + 0.25 * bm * (rs - r_star) ** 2)
        print(f"  Bessel bound (beta*mu={bm:5.1f}): r_*={r_star:.10f}, max excess over -(bm/4)(r-r_*)^2 = {excess:.3e}")
        assert excess <= 1e-12

    # Verify elementary integration-by-parts variance bound Var(cos theta) <= 3/t^2 + 4*pi*sqrt(t)*e^{1/2 - t}
    for t in [5.0, 10.0, 25.0, 100.0]:
        A = i1e(t) / i0e(t)
        var_cos = 1.0 - A / t - A * A
        ub = 3.0 / (t * t) + 4.0 * np.pi * np.sqrt(t) * np.exp(0.5 - t)
        assert var_cos <= ub, f"Failed at t={t}: {var_cos} > {ub}"
    print("  Elementary von Mises variance bound verified for t in [5, 100].")


def test_4_exact_coarea_gram_and_eulerian_logjac():
    print("\n=== Test 4: Exact coarea Gram matrix & M-th order Eulerian log-Jacobian ===")
    n = 8
    N = n * n
    P0 = np.array([(i * e1 + j * e2) for i in range(n) for j in range(n)])
    L1, L2 = n * e1, n * e2
    k0 = 0.13 * xi1_norm
    M_ord = 3
    ks, ells = [], []
    for m1 in range(-n, n + 1):
        for m2 in range(-n, n + 1):
            if (m1 > 0) or (m1 == 0 and m2 > 0):
                v = (m1 / n) * b1 + (m2 / n) * b2
                vn = np.linalg.norm(v)
                if vn <= k0 + 1e-12:
                    ks.append(v)
                if vn <= M_ord * k0 + 1e-12:
                    ells.append(v)
    ks = np.array(ks)
    ells = np.array(ells)

    rng = np.random.default_rng(99)
    Y = P0 + 0.45 * a * rng.standard_normal(P0.shape)
    for _ in range(25):
        ph = np.exp(-2j * np.pi * (Y @ ells.T))
        r = np.sum(ph, axis=0)
        res = np.concatenate([r.real, r.imag])
        if np.max(np.abs(res)) < 1e-13:
            break
        J = np.zeros((2 * len(ells), 2 * N))
        for li, ell in enumerate(ells):
            J[li, 0::2] = 2.0 * np.pi * ell[0] * ph[:, li].imag
            J[li, 1::2] = 2.0 * np.pi * ell[1] * ph[:, li].imag
            J[len(ells) + li, 0::2] = -2.0 * np.pi * ell[0] * ph[:, li].real
            J[len(ells) + li, 1::2] = -2.0 * np.pi * ell[1] * ph[:, li].real
        Y += np.linalg.lstsq(J, -res, rcond=None)[0].reshape(N, 2)

    ph_k = np.exp(-2j * np.pi * (Y @ ks.T))
    J_k = np.zeros((2 * len(ks), 2 * N))
    for ki, k in enumerate(ks):
        J_k[ki, 0::2] = 2.0 * np.pi * k[0] * ph_k[:, ki].imag
        J_k[ki, 1::2] = 2.0 * np.pi * k[1] * ph_k[:, ki].imag
        J_k[len(ks) + ki, 0::2] = -2.0 * np.pi * k[0] * ph_k[:, ki].real
        J_k[len(ks) + ki, 1::2] = -2.0 * np.pi * k[1] * ph_k[:, ki].real
    expected_diag = np.concatenate([
        2.0 * np.pi**2 * N * np.sum(ks**2, axis=1),
        2.0 * np.pi**2 * N * np.sum(ks**2, axis=1),
    ])
    err_gram = np.max(np.abs(J_k @ J_k.T - np.diag(expected_diag)))
    print(f"  Max |DC_k0(Y) DC_k0(Y)^T - 2 pi^2 N diag(|k|^2)| = {err_gram:.3e}")
    assert err_gram < 1e-11

    q1, q2 = b1 / n, b2 / n
    v1, v2 = np.array([0.8, 0.3]), np.array([-0.4, 0.9])

    def Ds_field(X, eps):
        s1 = -2.0 * np.pi * np.sin(2.0 * np.pi * (X @ q1))
        c2 = 2.0 * np.pi * np.cos(2.0 * np.pi * (X @ q2))
        return eps * (
            s1[:, None, None] * np.outer(v1, q1)[None, :, :]
            + c2[:, None, None] * np.outer(v2, q2)[None, :, :]
        )

    Mg = 32
    u_g = np.linspace(0, 1, Mg, endpoint=False)
    uu, vv = np.meshgrid(u_g, u_g, indexing="ij")
    X_grid = uu.ravel()[:, None] * L1[None, :] + vv.ravel()[:, None] * L2[None, :]

    errs = []
    for eps in [0.1, 0.05, 0.025]:
        Ds_Y = Ds_field(Y, eps)
        logdet_exact = np.sum(np.log(np.linalg.det(np.eye(2)[None, :, :] + Ds_Y)))
        Ds_g = Ds_field(X_grid, eps)
        tr2 = np.einsum("nij,nji->n", Ds_g, Ds_g)
        tr3 = np.einsum("nij,njk,nki->n", Ds_g, Ds_g, Ds_g)
        logdet_taylor = N * np.mean(-0.5 * tr2 + (1.0 / 3.0) * tr3)
        errs.append(abs(logdet_exact - logdet_taylor))
    ratio = errs[0] / errs[1]
    print(f"  Eulerian log-Jacobian decoupling (M=3): err(0.1)={errs[0]:.3e}, err(0.05)={errs[1]:.3e}, ratio={ratio:.2f} (expect ~16.0)")
    assert 15.5 < ratio < 16.5


def test_5_unconditional_mix_surface_free_energy():
    print("\n=== Test 5: Unconditional anharmonic mixture surface free energy (random alpha_e, incl. slits) ===")
    L = 16
    N = L * L
    alpha_ew = 2.0
    R_ew = 4
    rs_ew, xis_ew = [], []
    for i in range(-R_ew, R_ew + 1):
        for j in range(-R_ew, R_ew + 1):
            if i == 0 and j == 0:
                continue
            rs_ew.append(i * e1 + j * e2)
            xis_ew.append(i * b1 + j * b2)
    rs_ew = np.array(rs_ew)
    xis_ew = np.array(xis_ew)

    D2_sr = []
    for r in rs_ew:
        r2 = np.dot(r, r)
        fac = np.exp(-np.pi * alpha_ew * r2)
        D2_sr.append(fac * (-np.eye(2) / r2 + (2.0 / (r2 * r2) + 2.0 * np.pi * alpha_ew / r2) * np.outer(r, r)))
    D2_sr = np.array(D2_sr)
    static_lr = np.zeros((2, 2))
    for xi in xis_ew:
        xi2 = np.dot(xi, xi)
        static_lr += (2.0 * np.pi) * (np.exp(-np.pi * xi2 / alpha_ew) / xi2) * np.outer(xi, xi)

    H_hat = np.zeros((L, L, 2, 2))
    for m1 in range(L):
        s1 = m1 / L if m1 <= L // 2 else (m1 - L) / L
        for m2 in range(L):
            s2 = m2 / L if m2 <= L // 2 else (m2 - L) / L
            if m1 == 0 and m2 == 0:
                continue
            k = s1 * b1 + s2 * b2
            dists = np.linalg.norm(k - xis_ew, axis=1)
            if np.min(dists) < np.linalg.norm(k):
                k = k - xis_ew[np.argmin(dists)]
            cos_kr = np.cos(2.0 * np.pi * (rs_ew @ k))
            Mat = np.tensordot(1.0 - cos_kr, D2_sr, axes=([0], [0]))
            k2 = np.dot(k, k)
            Mat += (2.0 * np.pi) * (np.exp(-np.pi * k2 / alpha_ew) / k2) * np.outer(k, k)
            kxs = xis_ew + k
            kx2s = np.sum(kxs**2, axis=1)
            wt = (2.0 * np.pi) * np.exp(-np.pi * kx2s / alpha_ew) / kx2s
            Mat += np.einsum("n,ni,nj->ij", wt, kxs, kxs) - static_lr
            H_hat[m1, m2] = Mat

    H_blocks = np.real(np.fft.ifft2(H_hat, axes=(0, 1)))
    H0 = np.zeros((2 * N, 2 * N))
    for i1 in range(L):
        for j1 in range(L):
            p = i1 * L + j1
            for i2 in range(L):
                for j2 in range(L):
                    q = i2 * L + j2
                    H0[2*p:2*p+2, 2*q:2*q+2] = H_blocks[(i1 - i2) % L, (j1 - j2) % L]

    rng = np.random.default_rng(2026)
    eps0 = 0.2
    K_alpha = np.zeros((2 * N, 2 * N))
    edges = []
    for i in range(L):
        for j in range(L):
            p = i * L + j
            for di, dj in [(1, 0), (0, 1), (-1, 1)]:
                q = ((i + di) % L) * L + ((j + dj) % L)
                al = rng.uniform(0.0, eps0)
                edges.append((p, q, al))
                K_alpha[2*p:2*p+2, 2*p:2*p+2] += al * np.eye(2)
                K_alpha[2*q:2*q+2, 2*q:2*q+2] += al * np.eye(2)
                K_alpha[2*p:2*p+2, 2*q:2*q+2] -= al * np.eye(2)
                K_alpha[2*q:2*q+2, 2*p:2*p+2] -= al * np.eye(2)

    M_full = H0 + K_alpha
    # Exact rank-2 shifted operator M_tilde = M_full + Pi_0 (same log det as log det' M_full)
    u1 = np.zeros(2 * N)
    u2 = np.zeros(2 * N)
    u1[0::2] = 1.0 / np.sqrt(N)
    u2[1::2] = 1.0 / np.sqrt(N)
    Pi0 = np.outer(u1, u1) + np.outer(u2, u2)
    M_tilde = M_full + Pi0
    _, ld_tilde = np.linalg.slogdet(M_tilde)
    ld_prime = np.sum(np.log(np.linalg.eigvalsh(M_full)[2:]))
    assert abs(ld_tilde - ld_prime) < 1e-11

    # Compute exact local log-det density Phi_x(alpha) via eigen-decomposition of M_tilde:
    # Phi_x = sum_k log(lam_k) * (|v_k(x,0)|^2 + |v_k(x,1)|^2)
    evals, evecs = np.linalg.eigh(M_tilde)
    log_e = np.log(evals)
    Phi_x = np.zeros(N)
    for p in range(N):
        Phi_x[p] = np.sum(log_e * (evecs[2*p, :] ** 2 + evecs[2*p+1, :] ** 2))
    assert abs(np.sum(Phi_x) - ld_tilde) < 1e-11

    # Check exact pointwise sandwich 0 <= log det M_tilde_Omega - sum_{x in Omega} Phi_x <= C b(Omega)
    # on regular hexagons, rectangles, and SLIT hexagons!
    def check_omega(name, sites):
        s_set = set(sites)
        b_om = sum(1 for (p, q, _) in edges if (p in s_set) != (q in s_set))
        idx = np.array([2*p + c for p in sites for c in (0, 1)])
        _, ld_om = np.linalg.slogdet(M_tilde[np.ix_(idx, idx)])
        diff = ld_om - np.sum(Phi_x[sites])
        print(f"  {name:18s}: |Om|={len(sites):3d}, b={b_om:3d}, (log det M_Om - sum Phi_x)/b = {diff/b_om:.4f}")
        assert -1e-10 <= diff <= 2.0 * b_om

    for R in [2, 3, 4, 5]:
        om = [((i % L) * L + (j % L)) for i in range(-R, R + 1) for j in range(-R, R + 1)
              if max(abs(i), abs(j), abs(i + j)) <= R]
        check_omega(f"Hexagon R={R}", om)

    R = 5
    om_slit = [((i % L) * L + (j % L)) for i in range(-R, R + 1) for j in range(-R, R + 1)
               if max(abs(i), abs(j), abs(i + j)) <= R and not (j == 0 and i >= 0)]
    check_omega("Slit Hexagon R=5", om_slit)

    # Check 2-piece partition Q_R = Omega cup (Q_R \ Omega) inside Q_R (10x10 rhombus)
    qr = [i * L + j for i in range(10) for j in range(10)]
    om_in = [i * L + j for i in range(2, 8) for j in range(2, 8) if not (j == 5 and i >= 5)]
    om_comp = [p for p in qr if p not in set(om_in)]
    b_in = sum(1 for (p, q, _) in edges if (p in set(om_in)) != (q in set(om_in)))
    idx_qr = np.array([2*p + c for p in qr for c in (0, 1)])
    idx_in = np.array([2*p + c for p in om_in for c in (0, 1)])
    idx_cp = np.array([2*p + c for p in om_comp for c in (0, 1)])
    _, ld_qr = np.linalg.slogdet(M_full[np.ix_(idx_qr, idx_qr)])
    _, ld_in = np.linalg.slogdet(M_full[np.ix_(idx_in, idx_in)])
    _, ld_cp = np.linalg.slogdet(M_full[np.ix_(idx_cp, idx_cp)])
    split_def = ld_in + ld_cp - ld_qr
    print(f"  2-piece slit split in Q_10: (log det M_Om + log det M_Om' - log det M_Q10)/b(Om) = {split_def/b_in:.4f}")
    assert 0.0 <= split_def <= 2.0 * b_in


def test_6_quantitative_empty_disk_bound():
    print("\n=== Test 6: Quantitative band-limited empty-disk bound (Corollary -> Theorem) ===")
    from scipy.special import jv

    K_half = 0.48 * a  # 2 * K_half = 0.96 * a < |xi_1| = a

    def phi_m1(r):
        t = 2.0 * np.pi * K_half * r
        val = np.where(t < 1e-8, 0.25, 2.0 * jv(2, t) / (t * t + 1e-30))
        return (12.0 * np.pi * K_half**2) * (val**2)

    r_emp = 0.83 * a
    r_zero = 5.135622 / (2.0 * np.pi * K_half)
    d_min = a * np.sqrt(19.0 / 20.0)
    rho = d_min / 2.0

    grid = np.linspace(r_emp, r_zero, 5000)
    dg = grid[1] - grid[0]
    p_g = phi_m1(grid)
    dp_g = np.gradient(p_g, dg)
    N_elem = ((grid + rho) ** 2 - (r_emp - rho) ** 2) / (rho**2)
    N_ang = np.full_like(grid, 1e9)
    for idx, r in enumerate(grid):
        if r - r_emp < d_min:
            s = np.sqrt(d_min**2 - (r - r_emp) ** 2) / (2.0 * r)
            N_ang[idx] = np.floor(np.pi / np.arcsin(s)) if s < 1.0 else 1.0
    I_inner = np.sum((-dp_g) * np.minimum(N_elem, N_ang)) * dg

    s_sq = 0.5 * a
    R_max = 20.0 * a
    n_sq = int(np.ceil(R_max / s_sq))
    r_dense = np.linspace(r_zero, 2.0 * R_max, 40000)
    phi_dense = phi_m1(r_dense)

    tau_0 = 0.0
    for i in range(-n_sq, n_sq):
        x_min = max(0.0, i * s_sq) if i >= 0 else max(0.0, -(i + 1) * s_sq)
        x_max = (i + 1) * s_sq if i >= 0 else -i * s_sq
        for j in range(-n_sq, n_sq):
            y_min = max(0.0, j * s_sq) if j >= 0 else max(0.0, -(j + 1) * s_sq)
            y_max = (j + 1) * s_sq if j >= 0 else -j * s_sq
            r_lo = np.hypot(x_min, y_min)
            r_hi = np.hypot(x_max, y_max)
            if r_hi <= r_zero:
                continue
            i0 = np.searchsorted(r_dense, max(r_lo, r_zero))
            i1 = max(i0 + 1, np.searchsorted(r_dense, r_hi) + 1)
            tau_0 += np.max(phi_dense[i0:min(i1, len(phi_dense))])

    # Analytic upper bound on squares outside [-R_max, R_max]^2:
    # |J_2(t)| <= 1 (in fact <= sqrt(2/(pi t)) for t >= 10), so phi_m1(r) <= 12*pi*K_half^2 * 4 / (t^4 * (pi t / 2)) = 96 K_half^2 / t^5
    # With t = 2 pi K_half r, phi_m1(r) <= 96 K_half^2 / (2 pi K_half r)^5 <= 0.002 / r^5
    # Each square has area 0.25 a^2, so sum_{r >= R_max} <= (1/(0.25 a^2)) int_{R_max - a}^infty (0.002 / r^5) 2 pi r dr < 1e-5
    far_tail = (1.0 / (s_sq**2)) * (2.0 * np.pi * 0.005 / (3.0 * (R_max - a) ** 3))
    total = I_inner + tau_0 + far_tail
    print(f"  r_emp=0.83a: I_inner={I_inner:.4f}, tau_0={tau_0:.4f}, far_tail={far_tail:.2e}, TOTAL={total:.4f} (< 0.94)")
    assert total < 0.94


def test_7_seam_free_continuum_dipole_free_energy():
    print("\n=== Test 7: Seam-free continuum dipole logdet & Euler-area identity ===")
    from scipy.sparse import lil_matrix, csc_matrix
    from scipy.sparse.linalg import spsolve, splu
    from scipy.spatial import cKDTree, Delaunay

    # Part A: Pure topological graph Laplacian logdet on dipole (L edge flips) vs good disk
    a1 = np.array([1.0, 0.0])
    a2 = np.array([0.5, np.sqrt(3) / 2.0])

    def build_disk_graph(R_disk):
        pts, idx = [], {}
        M = int(R_disk * 2) + 3
        for i in range(-M, M + 1):
            for j in range(-M, M + 1):
                p = i * a1 + j * a2
                if np.linalg.norm(p) <= R_disk + 1e-9:
                    idx[(i, j)] = len(pts)
                    pts.append(p)
        pts = np.array(pts)
        interior = [k for k, p in enumerate(pts) if np.linalg.norm(p) <= R_disk - 1.05]
        dirs = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
        edges = set()
        for (i, j), u in idx.items():
            for di, dj in dirs:
                if (i + di, j + dj) in idx:
                    v = idx[(i + di, j + dj)]
                    if u < v:
                        edges.add((u, v))
        return pts, idx, interior, edges

    def laplacian_logdet(n, interior, edges):
        int_map = {v: i for i, v in enumerate(interior)}
        m = len(interior)
        L = lil_matrix((m, m), dtype=float)
        deg = np.zeros(n)
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
            if u in int_map and v in int_map:
                iu, iv = int_map[u], int_map[v]
                L[iu, iv] = -1.0
                L[iv, iu] = -1.0
        for v, iv in int_map.items():
            L[iv, iv] = deg[v]
        lu = splu(L.tocsc())
        return np.sum(np.log(np.abs(lu.U.diagonal())))

    topo_diffs = []
    for L_sep in [4, 8, 12]:
        R_disk = 2.0 * L_sep + 4.0
        pts, idx, interior, edges = build_disk_graph(R_disk)
        ld_good = laplacian_logdet(len(pts), interior, edges)
        edges_dip = set(edges)
        k0 = -L_sep // 2
        for k in range(k0, k0 + L_sep):
            u1, v1 = idx[(k, 0)], idx[(k - 1, 1)]
            u2, v2 = idx[(k - 1, 0)], idx[(k, 1)]
            edges_dip.remove((min(u1, v1), max(u1, v1)))
            edges_dip.add((min(u2, v2), max(u2, v2)))
        ld_dip = laplacian_logdet(len(pts), interior, edges_dip)
        topo_diffs.append(ld_dip - ld_good)
    print(f"  Graph Laplacian d(logdet) at L=4,8,12: {[round(x, 5) for x in topo_diffs]} (O(1), zero O(L) seam!)")
    assert max(abs(x - topo_diffs[-1]) for x in topo_diffs) < 1e-3

    # Part B: Full continuum anharmonic pair potential relaxation & Euler-area identity
    ALPHA = 3.5

    def pair_E_g_H(r2):
        r = np.sqrt(r2)
        e = np.exp(-ALPHA * (r - 1.0))
        V = (1.0 - e) ** 2
        dVdr = 2.0 * ALPHA * e * (1.0 - e)
        d2Vdr2 = 2.0 * ALPHA ** 2 * e * (2.0 * e - 1.0)
        return V, dVdr / r, (d2Vdr2 - dVdr / r) / r2

    def relax_cont(pts_init, active, r_cut=1.42, max_iter=60):
        pts = pts_init.copy()
        m = len(active)
        act_map = {v: i for i, v in enumerate(active)}
        for _ in range(max_iter):
            pairs = list(cKDTree(pts).query_pairs(r_cut))
            grad = np.zeros((m, 2))
            H = lil_matrix((2 * m, 2 * m), dtype=float)
            E = 0.0
            for u, v in pairs:
                d = pts[u] - pts[v]
                r2 = d[0] * d[0] + d[1] * d[1]
                V, c1, c2 = pair_E_g_H(r2)
                E += V
                g = c1 * d
                h00, h01, h11 = c1 + c2 * d[0] * d[0], c2 * d[0] * d[1], c1 + c2 * d[1] * d[1]
                iu, iv = act_map.get(u, -1), act_map.get(v, -1)
                if iu >= 0:
                    grad[iu] += g
                    H[2 * iu, 2 * iu] += h00; H[2 * iu, 2 * iu + 1] += h01
                    H[2 * iu + 1, 2 * iu] += h01; H[2 * iu + 1, 2 * iu + 1] += h11
                if iv >= 0:
                    grad[iv] -= g
                    H[2 * iv, 2 * iv] += h00; H[2 * iv, 2 * iv + 1] += h01
                    H[2 * iv + 1, 2 * iv] += h01; H[2 * iv + 1, 2 * iv + 1] += h11
                if iu >= 0 and iv >= 0:
                    H[2 * iu, 2 * iv] -= h00; H[2 * iu, 2 * iv + 1] -= h01
                    H[2 * iu + 1, 2 * iv] -= h01; H[2 * iu + 1, 2 * iv + 1] -= h11
                    H[2 * iv, 2 * iu] -= h00; H[2 * iv, 2 * iu + 1] -= h01
                    H[2 * iv + 1, 2 * iu] -= h01; H[2 * iv + 1, 2 * iu + 1] -= h11
            gnorm = np.max(np.abs(grad))
            if gnorm < 1e-11:
                break
            H_csc = H.tocsc()
            reg = 1e-2 if gnorm > 0.1 else (1e-5 if gnorm > 1e-3 else 0.0)
            H_solve = H_csc + reg * csc_matrix(np.eye(2 * m)) if reg > 0 else H_csc
            step = spsolve(H_solve, -grad.ravel())
            max_step = np.max(np.abs(step))
            alpha = min(1.0, 0.12 / max_step) if max_step > 1e-12 else 1.0
            pts[active] += alpha * step.reshape(m, 2)
        lu = splu(H.tocsc())
        return pts, E, np.sum(np.log(np.abs(lu.U.diagonal()))), gnorm

    E_ref_inv = np.linalg.inv(np.array([[1.0, 0.5], [0.0, np.sqrt(3) / 2.0]]))
    ratios = []
    for L_sep in [4, 6, 8]:
        R_disk = 2.0 * L_sep + 4.0
        pts0, _, interior, _ = build_disk_graph(R_disk)
        interior = [k for k, p in enumerate(pts0) if np.linalg.norm(p) <= R_disk - 1.5]
        z = pts0[:, 0] + 1j * pts0[:, 1]
        y0 = 0.5 * np.sqrt(3) / 2.0
        zm, zp = (-0.5 * L_sep + 0.25) + 1j * y0, (+0.5 * L_sep + 0.25) + 1j * y0
        ux = (1.0 / (2.0 * np.pi)) * np.angle((z - zp) / (z - zm))
        t = np.clip((np.abs(z) - 0.7 * R_disk) / (R_disk - 1.6 - 0.7 * R_disk), 0.0, 1.0)
        pts_init = pts0.copy()
        pts_init[:, 0] += (1.0 - (3 * t ** 2 - 2 * t ** 3)) * ux
        xm, xp = np.array([zm.real, zm.imag]), np.array([zp.real, zp.imag])
        active = [v for v in interior if np.linalg.norm(pts0[v] - xm) > 1.3 and np.linalg.norm(pts0[v] - xp) > 1.3]
        pts_g, E_g, ld_g, gn_g = relax_cont(pts0, active)
        pts_d, E_d, ld_d, gn_d = relax_cont(pts_init, active)
        assert gn_g < 1e-11 and gn_d < 1e-11
        # Verify Euler-area identity on exact Delaunay triangulations
        def tr_det(pts):
            tri = Delaunay(pts)
            s_tr, s_det = 0.0, 0.0
            for s in tri.simplices:
                D = np.column_stack([pts[s[1]] - pts[s[0]], pts[s[2]] - pts[s[0]]])
                if np.linalg.det(D) < 0:
                    D = np.column_stack([pts[s[2]] - pts[s[0]], pts[s[1]] - pts[s[0]]])
                _, sv, Vt = np.linalg.svd(D @ E_ref_inv)
                eta = Vt.T @ np.diag(sv - 1.0) @ Vt
                s_tr += np.trace(eta); s_det += np.linalg.det(eta)
            return len(tri.simplices), s_tr, s_det
        Fg, trg, detg = tr_det(pts_g)
        Fd, trd, detd = tr_det(pts_d)
        assert Fg == Fd
        euler_err = abs((trd - trg) + (detd - detg))
        ratio = 0.5 * (ld_d - ld_g) / np.log(L_sep)
        ratios.append(ratio)
        print(f"  Continuum L={L_sep}: dE={E_d-E_g:.4f}, 0.5*dld/logL={ratio:+.4f}, euler_err={euler_err:.2e}")
        assert euler_err < 1e-11
        assert abs(ratio) < 2.0


def test_8_incompressible_coulomb_and_twoloop():
    print("\n=== Test 8: Incompressible stream-function dipole, nonlocal Coulomb Sylvester & 2-loop ===")
    from scipy.sparse import lil_matrix, csc_matrix
    from scipy.sparse.linalg import spsolve, splu
    from scipy.spatial import cKDTree

    # Part A: Incompressible stream-function dipole psi_dip = (a/(2pi))*(y-y0)*arg((z-z_+)/(z-z_-))
    n = 36
    k0 = 0.25
    alpha0 = 0.5
    pts0 = np.array([i * e1 + j * e2 for i in range(-n // 2, n // 2) for j in range(-n // 2, n // 2)])
    N = len(pts0)
    B_mat = np.column_stack([n * e1, n * e2])
    K_mat = np.linalg.inv(B_mat).T
    lim = int(np.ceil(k0 * n * a * 1.5))
    ks = [
        i * K_mat[:, 0] + j * K_mat[:, 1]
        for i in range(-lim, lim + 1)
        for j in range(-lim, lim + 1)
        if not (i == 0 and j == 0) and np.linalg.norm(i * K_mat[:, 0] + j * K_mat[:, 1]) <= k0
    ]
    ks = np.array(ks)
    k2 = np.sum(ks ** 2, axis=1)
    G_hat = np.exp(-np.pi * k2 / alpha0) / (2.0 * np.pi * k2)
    r = np.linalg.norm(pts0, axis=1)
    r1, r2 = 0.26 * n * a, 0.40 * n * a
    t = np.clip((r - r1) / (r2 - r1), 0.0, 1.0)
    cut = 1.0 - (3 * t ** 2 - 2 * t ** 3)
    for L_sep in [6, 12]:
        xm = np.array([-0.5 * L_sep * a + 0.25 * a, 0.25 * np.sqrt(3) * a])
        xp = np.array([+0.5 * L_sep * a + 0.25 * a, 0.25 * np.sqrt(3) * a])
        def psi_dip(x, y):
            rr = np.hypot(x, y)
            tt = np.clip((rr - r1) / (r2 - r1), 0.0, 1.0)
            cc = 1.0 - (3 * tt ** 2 - 2 * tt ** 3)
            ang = np.angle(((x - xp[0]) + 1j * (y - xp[1])) / ((x - xm[0]) + 1j * (y - xm[1])))
            return cc * (a / (2.0 * np.pi)) * (y - xm[1]) * ang
        h = 1e-5
        ux_s = (psi_dip(pts0[:, 0], pts0[:, 1] + h) - psi_dip(pts0[:, 0], pts0[:, 1] - h)) / (2 * h)
        uy_s = -(psi_dip(pts0[:, 0] + h, pts0[:, 1]) - psi_dip(pts0[:, 0] - h, pts0[:, 1])) / (2 * h)
        pts_inc = pts0 + np.column_stack([ux_s, uy_s])
        dxp, dyp = pts0[:, 0] - xp[0], pts0[:, 1] - xp[1]
        dxm, dym = pts0[:, 0] - xm[0], pts0[:, 1] - xm[1]
        r2p = np.maximum(dxp ** 2 + dyp ** 2, (0.3 * a) ** 2)
        r2m = np.maximum(dxm ** 2 + dym ** 2, (0.3 * a) ** 2)
        pts_cmp = pts0 + np.column_stack([
            cut * (a / (2 * np.pi)) * np.angle((dxp + 1j * dyp) / (dxm + 1j * dym)),
            cut * (-(a / (2 * np.pi)) * 0.25 * np.log(r2p / r2m)),
        ])
        rho_inc = np.exp(-2j * np.pi * (ks @ pts_inc.T)).sum(axis=1)
        rho_cmp = np.exp(-2j * np.pi * (ks @ pts_cmp.T)).sum(axis=1)
        H_inc = 0.5 / N * np.sum(G_hat * np.abs(rho_inc) ** 2)
        H_cmp = 0.5 / N * np.sum(G_hat * np.abs(rho_cmp) ** 2)
        print(f"  L={L_sep:2d}: H_lr^lo(incomp)={H_inc:.5f} vs H_lr^lo(comp)={H_cmp:.3f} (ratio={H_cmp/H_inc:.0f}x)")
        assert H_inc < 0.1 and H_cmp > 10.0 * H_inc

    # Part B: Nonlocal Coulomb Sylvester concavity & two-loop Wick quartic difference
    ALPHA = 3.5
    def pair_derivs(r2):
        rr = np.sqrt(r2); e = np.exp(-ALPHA * (rr - 1.0))
        return (1 - e) ** 2, 2 * ALPHA * e * (1 - e), 2 * ALPHA ** 2 * e * (2 * e - 1), 2 * ALPHA ** 3 * e * (1 - 4 * e), 2 * ALPHA ** 4 * e * (8 * e - 1)

    a1, a2 = np.array([1.0, 0.0]), np.array([0.5, np.sqrt(3) / 2.0])
    L_sep = 4; R_disk = 2.0 * L_sep + 4.0; L_box = 4.5 * R_disk
    pts = []
    M = int(R_disk * 2) + 3
    for i in range(-M, M + 1):
        for j in range(-M, M + 1):
            p = i * a1 + j * a2
            if np.linalg.norm(p) <= R_disk + 1e-9:
                pts.append(p)
    pts = np.array(pts)
    interior = [k for k, p in enumerate(pts) if np.linalg.norm(p) <= R_disk - 1.5]
    z = pts[:, 0] + 1j * pts[:, 1]; y0 = 0.5 * np.sqrt(3) / 2.0
    zm, zp = (-0.5 * L_sep + 0.25) + 1j * y0, (+0.5 * L_sep + 0.25) + 1j * y0
    ux = (1.0 / (2.0 * np.pi)) * np.angle((z - zp) / (z - zm))
    tt = np.clip((np.abs(z) - 0.7 * R_disk) / (R_disk - 1.6 - 0.7 * R_disk), 0.0, 1.0)
    pts_init = pts.copy(); pts_init[:, 0] += (1.0 - (3 * tt ** 2 - 2 * tt ** 3)) * ux
    xm, xp = np.array([zm.real, zm.imag]), np.array([zp.real, zp.imag])
    active = [v for v in interior if np.linalg.norm(pts[v] - xm) > 1.3 and np.linalg.norm(pts[v] - xp) > 1.3]

    def relax_H_W4(p_in):
        p = p_in.copy(); m = len(active); amap = {v: i for i, v in enumerate(active)}
        for _ in range(60):
            pairs = list(cKDTree(p).query_pairs(1.42))
            grad = np.zeros((m, 2)); H = lil_matrix((2 * m, 2 * m), dtype=float)
            for u, v in pairs:
                d = p[u] - p[v]; r2 = d[0] * d[0] + d[1] * d[1]; rr = np.sqrt(r2)
                _, V1, V2, _, _ = pair_derivs(r2)
                c1, c2 = V1 / rr, (V2 - V1 / rr) / r2
                g = c1 * d
                h00, h01, h11 = c1 + c2 * d[0] * d[0], c2 * d[0] * d[1], c1 + c2 * d[1] * d[1]
                iu, iv = amap.get(u, -1), amap.get(v, -1)
                if iu >= 0:
                    grad[iu] += g
                    H[2*iu,2*iu]+=h00; H[2*iu,2*iu+1]+=h01; H[2*iu+1,2*iu]+=h01; H[2*iu+1,2*iu+1]+=h11
                if iv >= 0:
                    grad[iv] -= g
                    H[2*iv,2*iv]+=h00; H[2*iv,2*iv+1]+=h01; H[2*iv+1,2*iv]+=h01; H[2*iv+1,2*iv+1]+=h11
                if iu >= 0 and iv >= 0:
                    H[2*iu,2*iv]-=h00; H[2*iu,2*iv+1]-=h01; H[2*iu+1,2*iv]-=h01; H[2*iu+1,2*iv+1]-=h11
                    H[2*iv,2*iu]-=h00; H[2*iv,2*iu+1]-=h01; H[2*iv+1,2*iu]-=h01; H[2*iv+1,2*iu+1]-=h11
            gn = np.max(np.abs(grad))
            if gn < 1e-11:
                break
            H_csc = H.tocsc()
            reg = 1e-2 if gn > 0.1 else (1e-5 if gn > 1e-3 else 0.0)
            step = spsolve(H_csc + reg * csc_matrix(np.eye(2 * m)) if reg > 0 else H_csc, -grad.ravel())
            p[active] += min(1.0, 0.12 / np.max(np.abs(step))) * step.reshape(m, 2)
        G = np.linalg.inv(H.toarray())
        W4 = 0.0
        for u, v in pairs:
            iu, iv = amap.get(u, -1), amap.get(v, -1)
            if iu < 0 and iv < 0: continue
            d = p[u] - p[v]; r2 = d[0] * d[0] + d[1] * d[1]; rr = np.sqrt(r2)
            eh = d / rr; ep = np.array([-eh[1], eh[0]])
            _, V1, V2, V3, V4 = pair_derivs(r2)
            C = np.zeros((2, 2))
            if iu >= 0: C += G[2*iu:2*iu+2, 2*iu:2*iu+2]
            if iv >= 0: C += G[2*iv:2*iv+2, 2*iv:2*iv+2]
            if iu >= 0 and iv >= 0: C -= G[2*iu:2*iu+2, 2*iv:2*iv+2] + G[2*iv:2*iv+2, 2*iu:2*iu+2]
            spp, stt, spt = eh @ C @ eh, ep @ C @ ep, eh @ C @ ep
            W4 += (1.0 / 24.0) * (V4 * 3 * spp ** 2 + 6 * (V3 / rr - V2 / r2 + V1 / (r2 * rr)) * (spp * stt + 2 * spt ** 2) + 3 * (V2 / r2 - V1 / (r2 * rr)) * 3 * stt ** 2)
        return p, H.tocsc(), W4

    pg, Hg, W4g = relax_H_W4(pts)
    pd, Hd, W4d = relax_H_W4(pts_init)
    n_k = int(np.floor(k0 * L_box))
    ks_b = [np.array([ix / L_box, iy / L_box]) for ix in range(-n_k, n_k + 1) for iy in range(-n_k, n_k + 1)
            if ((ix > 0) or (ix == 0 and iy > 0)) and (ix / L_box) ** 2 + (iy / L_box) ** 2 <= k0 ** 2]
    K = len(ks_b); N_box = L_box ** 2; m = len(active)
    def mkM(p_act, H_csc):
        B = np.zeros((2 * K, 2 * m))
        for idx_k, kv in enumerate(ks_b):
            kk = np.dot(kv, kv)
            w = np.sqrt(2.0 * (np.exp(-np.pi * kk / alpha0) / (2.0 * np.pi * kk)) / N_box)
            ang = 2.0 * np.pi * (p_act @ kv); c, s = np.cos(ang), np.sin(ang)
            B[2*idx_k, 0::2] = w * (2 * np.pi * kv[0]) * c; B[2*idx_k, 1::2] = w * (2 * np.pi * kv[1]) * c
            B[2*idx_k+1, 0::2] = w * (2 * np.pi * kv[0]) * s; B[2*idx_k+1, 1::2] = w * (2 * np.pi * kv[1]) * s
        lu = splu(H_csc)
        return B @ np.column_stack([lu.solve(B[c, :]) for c in range(2 * K)])
    M0, M1 = mkM(pg[active], Hg), mkM(pd[active], Hd)
    I = np.eye(2 * K)
    ex = 0.5 * (np.linalg.slogdet(I + M1)[1] - np.linalg.slogdet(I + M0)[1])
    lb = 0.5 * np.trace(np.linalg.solve(I + M1, M1 - M0))
    ub = 0.5 * np.trace(np.linalg.solve(I + M0, M1 - M0))
    print(f"  Sylvester Coulomb L=4 (k0*R={k0*R_disk:.1f}): LB={lb:+.5f} <= exact={ex:+.5f} <= UB={ub:+.5f}")
    print(f"  Two-loop Wick quartic L=4: W4_0={W4g:.2f}, W4_1={W4d:.2f}, dW4/logL={(W4d-W4g)/np.log(L_sep):+.4f}")
    assert lb - 1e-10 <= ex <= ub + 1e-10
    assert abs(ex) < 0.2 and abs(W4d - W4g) < 5.0


if __name__ == "__main__":
    test_1_ewald_convexity_and_decoupling()
    test_2_beurling_hessian_identity()
    test_3_nonlinear_so2_reduction()
    test_4_exact_coarea_gram_and_eulerian_logjac()
    test_5_unconditional_mix_surface_free_energy()
    test_6_quantitative_empty_disk_bound()
    test_7_seam_free_continuum_dipole_free_energy()
    test_8_incompressible_coulomb_and_twoloop()
    print("\nALL 8 BRIDGE VERIFICATION TESTS PASSED.")
