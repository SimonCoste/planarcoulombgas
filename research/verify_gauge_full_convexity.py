#!/usr/bin/env python3
"""
CRITICAL TEST: Does the EXACT full nonlinear 2DOCP Hamiltonian H_{T_n}(A_2 + u)
become STRICTLY CONVEX (D^2 H >= c * H_infty) on typical thermal configurations,
compressions, and area-preserving rotations when expressed in the EXACT
Jacobian-1 nonlinear plasmon-gauge coordinates (u_T, tilde_u_L)?

Compare:
  - Linear coordinates u = (u_T, u_L): Remark 9.6(1) & 9.6(2) & thermal plasmon
    div(u_L) make D^2_u H go NEGATIVE!
  - Nonlinear Jacobian-1 plasmon-gauge coordinates (u_T, tilde_u_L):
      u(u_T, tilde_u_L) = u_T + tilde_u_L - G(u_T),
    where G(u_T) = P_L nabla (-Delta)^{-1} det(D u_T) (Jacobian = 1!).
"""

import math
import numpy as np

a_lat = math.sqrt(2.0 / math.sqrt(3.0))
v1 = np.array([a_lat, 0.0])
v2 = np.array([0.5 * a_lat, 0.5 * math.sqrt(3.0) * a_lat])


def build_torus(N):
    coords = np.zeros((N, N, 2))
    for i in range(N):
        for j in range(N):
            coords[i, j] = i * v1 + j * v2
    M = np.column_stack([N * v1, N * v2])
    M_inv = np.linalg.inv(M)
    B_rec = 2.0 * math.pi * np.linalg.inv(np.column_stack([v1, v2])).T
    k_grid = np.zeros((N, N, 2))
    for i in range(N):
        ii = i if i <= N // 2 else i - N
        for j in range(N):
            jj = j if j <= N // 2 else j - N
            k_grid[i, j] = (ii / N) * B_rec[:, 0] + (jj / N) * B_rec[:, 1]
    return coords, M, M_inv, k_grid


def ewald_energy_and_grad_hess(X, M, M_inv, alpha_ew=1.5):
    """
    Exact periodic 2DOCP energy H(X), gradient g (N_pts, 2), and full Hessian Hmat (2*N_pts, 2*N_pts).
    X has shape (N_pts, 2).
    """
    N_pts = X.shape[0]
    V = abs(np.linalg.det(M))
    B = 2.0 * math.pi * M_inv.T  # columns are reciprocal basis of torus

    # Reciprocal vectors G != 0 for torus
    # Need |G|^2 / (4 alpha) <= 25 => |G| <= 10 sqrt(alpha)
    G_max = int(math.ceil(8.0 * math.sqrt(alpha_ew) * math.sqrt(N_pts) / (2 * math.pi))) + 2
    # Actually faster: just bound directly
    G_vecs = []
    # Since M has columns of length N*a, B has columns of length 2pi/(N*a)
    norm_b = np.linalg.norm(B[:, 0])
    m_max = int(math.ceil(9.0 * math.sqrt(alpha_ew) / norm_b)) + 1
    for m1 in range(-m_max, m_max + 1):
        for m2 in range(-m_max, m_max + 1):
            if m1 == 0 and m2 == 0:
                continue
            G = m1 * B[:, 0] + m2 * B[:, 1]
            g2 = np.dot(G, G)
            if g2 <= 64.0 * alpha_ew:
                G_vecs.append(G)
    G_vecs = np.array(G_vecs)
    G2 = np.sum(G_vecs**2, axis=1)
    # Weight in Fourier sum: H_long = (pi / V) sum_{G!=0} (e^{-|G|^2/(4a)}/|G|^2) |sum_i e^{i G.x_i}|^2
    wG = (2.0 * math.pi / V) * np.exp(-G2 / (4.0 * alpha_ew)) / G2

    # Compute S(G) = sum_i e^{i G . x_i}
    phases = X @ G_vecs.T  # (N_pts, nG)
    cosP = np.cos(phases)
    sinP = np.sin(phases)
    Sc = np.sum(cosP, axis=0)  # (nG,)
    Ss = np.sum(sinP, axis=0)

    E_long = 0.5 * np.sum(wG * (Sc**2 + Ss**2))

    # Gradient of E_long w.r.t. x_i:
    # d/dx_i [ 0.5 * wG * (Sc^2 + Ss^2) ] = wG * (Sc * (-sinP_i) + Ss * cosP_i) * G
    # = wG * (Ss * cosP - Sc * sinP) * G
    coeff_g = wG[None, :] * (Ss[None, :] * cosP - Sc[None, :] * sinP)  # (N_pts, nG)
    grad = coeff_g @ G_vecs  # (N_pts, 2)

    # Hessian of E_long:
    # Off-diagonal (i != j): sum_G wG * cos(G.(x_i - x_j)) * G G^T
    # = sum_G wG * (cosP_i cosP_j + sinP_i sinP_j) G G^T
    # Diagonal (i == j): add -sum_G wG * (Sc * cosP_i + Ss * sinP_i) G G^T + sum_G wG G G^T
    # Wait: d/dx_j [ wG (Ss cosP_i - Sc sinP_i) G ]
    # = wG [ (cosP_j cosP_i + sinP_j sinP_i) G G^T ] for j != i,
    # and for j == i: wG [ (cosP_i^2 + sinP_i^2) - (Ss sinP_i + Sc cosP_i) ] G G^T!
    # We can build the full (2 N_pts, 2 N_pts) Hessian cleanly via matrix products!
    # Let A_c[i, g] = sqrt(wG) cosP[i, g] * G[g, a], A_s[i, g] = sqrt(wG) sinP[i, g] * G[g, a]
    swG = np.sqrt(wG)
    Ac = np.zeros((2 * N_pts, len(G_vecs)))
    As = np.zeros((2 * N_pts, len(G_vecs)))
    for a in range(2):
        Ac[a::2, :] = cosP * (swG * G_vecs[:, a])[None, :]
        As[a::2, :] = sinP * (swG * G_vecs[:, a])[None, :]
    Hess = Ac @ Ac.T + As @ As.T

    # Diagonal correction: -sum_G wG (Sc cosP_i + Ss sinP_i) G G^T
    diag_w = wG[None, :] * (Sc[None, :] * cosP + Ss[None, :] * sinP)  # (N_pts, nG)
    GG = G_vecs[:, :, None] * G_vecs[:, None, :]  # (nG, 2, 2)
    diag_blocks = np.tensordot(diag_w, GG, axes=([1], [0]))  # (N_pts, 2, 2)
    for i in range(N_pts):
        Hess[2 * i:2 * i + 2, 2 * i:2 * i + 2] -= diag_blocks[i]

    # Short-range Ewald part: g_short(r) = 1/2 E_1(alpha r^2)
    # g_short'(r) = -e^{-a r^2} / r, Dg(r) = -(e^{-a r^2}/r^2) r
    # D^2 g_short(r) = (e^{-a r^2}/r^2) * [ (2 + 2 a r^2) r r^T / r^2 - I ]
    # Cutoff: alpha r^2 <= 28 => r <= sqrt(28/alpha)
    r_cut = math.sqrt(28.0 / alpha_ew)
    from scipy.special import exp1
    E_short = 0.0
    # Pairwise displacements wrapped to fundamental cell + periodic images up to r_cut
    for i in range(N_pts):
        diff = X[i] - X  # (N_pts, 2)
        frac = diff @ M_inv.T
        frac -= np.round(frac)
        base = frac @ M.T
        # Check periodic shifts n1, n2 in {-1, 0, 1}
        for s1 in (-1, 0, 1):
            for s2 in (-1, 0, 1):
                shift = s1 * M[:, 0] + s2 * M[:, 1]
                r = base + shift
                r2 = np.sum(r**2, axis=1)
                mask = (r2 > 1e-12) & (r2 < r_cut**2)
                js = np.where(mask)[0]
                if len(js) == 0:
                    continue
                rj = r[js]
                r2j = r2[js]
                E_short += 0.25 * np.sum(exp1(alpha_ew * r2j))
                ex = np.exp(-alpha_ew * r2j)
                # grad_i += sum_j Dg(x_i - x_j) = -sum_j (e^{-a r^2}/r^2) r
                grad[i] -= np.sum((ex / r2j)[:, None] * rj, axis=0)
                # Hessian:
                # H_ii += sum_j D^2 g_short(r_ij)
                # H_ij -= D^2 g_short(r_ij) (note if j == i for periodic image s != 0, pair (i, i+shift) contributes 0 to u_i - u_i!)
                for idx_k, j in enumerate(js):
                    if j == i:
                        continue
                    rv = rj[idx_k]
                    rr = r2j[idx_k]
                    c = ex[idx_k] / rr
                    Hloc = c * ((2.0 + 2.0 * alpha_ew * rr) * np.outer(rv, rv) / rr - np.eye(2))
                    Hess[2 * i:2 * i + 2, 2 * i:2 * i + 2] += Hloc
                    Hess[2 * i:2 * i + 2, 2 * j:2 * j + 2] -= Hloc

    return E_long + E_short, grad, Hess


def helmholtz_proj(u_grid, k_grid):
    """Split periodic field u_grid (N, N, 2) into u_T (div=0), u_L (curl=0), zero mode dropped."""
    N = u_grid.shape[0]
    uk = np.fft.fft2(u_grid, axes=(0, 1))
    uk[0, 0] = 0.0
    k2 = np.sum(k_grid**2, axis=2)
    k2_safe = np.where(k2 > 1e-12, k2, 1.0)
    kdotu = np.sum(k_grid * uk, axis=2)
    uLk = k_grid * (kdotu / k2_safe)[:, :, None]
    uLk[0, 0] = 0.0
    uTk = uk - uLk
    return np.fft.ifft2(uTk, axes=(0, 1)).real, np.fft.ifft2(uLk, axes=(0, 1)).real


def gauge_shift_G(uT_grid, k_grid):
    """
    Compute G(u_T) = P_L nabla (-Delta)^{-1} det(D u_T) using spectral derivatives on the torus!
    Wait: check sign!
    det(I + Du) = 1 + div(u_L) + det(D u_T) + ...
    We want div(u_L) + det(D u_T) = div(tilde_u_L),
    so div(u_L) = div(tilde_u_L) - det(D u_T).
    Since div(nabla (-Delta)^{-1} f) = -f, we need:
    u_L = tilde_u_L + nabla (-Delta)^{-1} det(D u_T)   [Wait: check sign carefully!]
    Let f = det(D u_T). In Fourier space, div(v) -> i k . v_k,
    so we want i k . G_k = -f_k => G_k = (i k / |k|^2) f_k!
    Check: i k . (i k / |k|^2) f_k = -(|k|^2/|k|^2) f_k = -f_k!
    Then u_L = tilde_u_L + G(u_T) gives div(u_L) = div(tilde_u_L) - det(D u_T),
    i.e., div(u_L) + det(D u_T) = div(tilde_u_L)!
    Let's check on rigid rotation u_T = delta * (-y, x), u_L = -0.5 delta^2 (x, y):
      det(D u_T) = +delta^2 > 0, div(u_L) = -delta^2 < 0,
      so div(u_L) + det(D u_T) = 0 => tilde_u_L = 0!
    """
    N = uT_grid.shape[0]
    uTk = np.fft.fft2(uT_grid, axes=(0, 1))
    # Spectral derivatives du_a / dx_b
    du = np.zeros((N, N, 2, 2))
    for a in range(2):
        for b in range(2):
            du[:, :, a, b] = np.fft.ifft2(1j * k_grid[:, :, b] * uTk[:, :, a]).real
    det_du = du[:, :, 0, 0] * du[:, :, 1, 1] - du[:, :, 0, 1] * du[:, :, 1, 0]
    fk = np.fft.fft2(det_du)
    fk[0, 0] = 0.0
    k2 = np.sum(k_grid**2, axis=2)
    k2_safe = np.where(k2 > 1e-12, k2, 1.0)
    Gk = (1j * k_grid / k2_safe[:, :, None]) * fk[:, :, None]
    Gk[0, 0] = 0.0
    return np.fft.ifft2(Gk, axes=(0, 1)).real


def map_gauge_to_u(uT_grid, tuL_grid, k_grid):
    return uT_grid + tuL_grid + gauge_shift_G(uT_grid, k_grid)


def hessian_in_gauge_coords(uT_grid, tuL_grid, coords, M, M_inv, k_grid):
    """
    Compute exact Hessian of H(A_2 + u(u_T, tilde_u_L)) w.r.t. (u_T, tilde_u_L)
    using exact chain rule:
      d^2 H / d z^2 [v, v] = D^2 H(u) [du(v), du(v)] + <grad H(u), d^2 u(v, v)>.
    Here u(z) = u_T + tilde_u_L + G(u_T), where G(u_T) is purely QUADRATIC in u_T!
    So:
      du(v) = v_T + v_L + B_G(u_T, v_T)
      d^2 u(v, v) = 2 * G(v_T) !
    """
    N = coords.shape[0]
    N_pts = N * N
    u_grid = map_gauge_to_u(uT_grid, tuL_grid, k_grid)
    X = (coords + u_grid).reshape(N_pts, 2)
    E, grad, Hess_u = ewald_energy_and_grad_hess(X, M, M_inv)
    grad_grid = grad.reshape(N, N, 2)

    # Build orthonormal basis of zero-mean fields: split into T and L modes in Fourier space
    # Even simpler: assemble the exact (2 N_pts x 2 N_pts) matrices in physical coordinates!
    # Wait: let P_T be the projector onto u_T, P_L onto u_L.
    # For any perturbation dv = (dv_T + dv_L) in physical space (2 N_pts vector):
    #   du(dv) = dv + B_G(u_T, P_T dv)   (linear map J_map: R^{2N^2} -> R^{2N^2})
    #   <grad, d^2 u(dv, dv)> = 2 <grad, G(P_T dv)>  (quadratic form Q_corr in P_T dv!)
    # Let's build J_map and Q_corr explicitly for N=10 (2 N^2 = 200, instant!)
    dim = 2 * N_pts
    J_map = np.zeros((dim, dim))
    # Precompute Jacobian of G at u_T by exact polarization: B_G(u_T, v_T) = G(u_T + v_T) - G(u_T) - G(v_T)
    G_uT = gauge_shift_G(uT_grid, k_grid)
    # Build Q_corr via exact polarization: <grad, G(v1 + v2) - G(v1) - G(v2)>
    # Actually faster: use FFT matrix for P_T, or simply loop over columns (dim = 200 takes < 0.1s!)
    basis_T = []
    for col in range(dim):
        e = np.zeros(dim)
        e[col] = 1.0
        eg = e.reshape(N, N, 2)
        eT, eL = helmholtz_proj(eg, k_grid)
        basis_T.append(eT)
        dG = gauge_shift_G(uT_grid + eT, k_grid) - G_uT - gauge_shift_G(eT, k_grid)
        J_map[:, col] = (eT + eL + dG).reshape(dim)

    # Also build Q_corr[a, b] = <grad, G(eT_a + eT_b) - G(eT_a) - G(eT_b)>
    # Notice: <grad, G(v_T)> = <grad_L, nabla (-Delta)^{-1} det(D v_T)> = <phi_grad, det(D v_T)>!
    # Compute phi_grad = (-Delta)^{-1} (-div grad) in ONE FFT!
    # Check sign: <grad, G(v_T)> = sum_k grad_k^* . (i k / |k|^2) f_k = sum_k ( (-i k . grad_k)/|k|^2 )^* f_k
    # = sum_x phi_grad(x) * det(D v_T(x))!
    gk = np.fft.fft2(grad_grid, axes=(0, 1))
    k2 = np.sum(k_grid**2, axis=2)
    k2_safe = np.where(k2 > 1e-12, k2, 1.0)
    phi_k = (-1j * np.sum(k_grid * gk, axis=2)) / k2_safe
    phi_k[0, 0] = 0.0
    phi_grad = np.fft.ifft2(phi_k).real  # (N, N)

    # Quick check of <grad, G(v)> == sum phi_grad * det(D v_T)
    v_test = basis_T[0] + 0.5 * basis_T[3]
    lhs = np.sum(grad_grid * gauge_shift_G(v_test, k_grid))
    vTk = np.fft.fft2(v_test, axes=(0, 1))
    du = np.zeros((N, N, 2, 2))
    for a in range(2):
        for b in range(2):
            du[:, :, a, b] = np.fft.ifft2(1j * k_grid[:, :, b] * vTk[:, :, a]).real
    rhs = np.sum(phi_grad * (du[:, :, 0, 0] * du[:, :, 1, 1] - du[:, :, 0, 1] * du[:, :, 1, 0]))
    assert abs(lhs - rhs) < 1e-10 * (1 + abs(lhs)), f"Sign check failed: {lhs} vs {rhs}"

    # Precompute du for each basis_T[col]
    du_all = np.zeros((dim, N, N, 2, 2))
    for col in range(dim):
        vTk = np.fft.fft2(basis_T[col], axes=(0, 1))
        for a in range(2):
            for b in range(2):
                du_all[col, :, :, a, b] = np.fft.ifft2(1j * k_grid[:, :, b] * vTk[:, :, a]).real

    # Q_corr[a, b] = sum_x phi_grad(x) * [ du_a[0,0] du_b[1,1] + du_a[1,1] du_b[0,0] - du_a[0,1] du_b[1,0] - du_a[1,0] du_b[0,1] ]
    d00 = du_all[:, :, :, 0, 0].reshape(dim, N_pts)
    d11 = du_all[:, :, :, 1, 1].reshape(dim, N_pts)
    d01 = du_all[:, :, :, 0, 1].reshape(dim, N_pts)
    d10 = du_all[:, :, :, 1, 0].reshape(dim, N_pts)
    w = phi_grad.reshape(N_pts)
    Q_corr = (d00 * w) @ d11.T + (d11 * w) @ d00.T - (d01 * w) @ d10.T - (d10 * w) @ d01.T

    Hess_gauge = J_map.T @ Hess_u @ J_map + Q_corr
    return Hess_u, Hess_gauge


N = 10
coords, M, M_inv, k_grid = build_torus(N)
N_pts = N * N
dim = 2 * N_pts

# Reference harmonic Hessian H_0 at A_2
_, _, H0 = ewald_energy_and_grad_hess(coords.reshape(N_pts, 2), M, M_inv)
evals0, evecs0 = np.linalg.eigh(H0)
# Drop the 2 zero translation modes
nz = evals0 > 1e-8
P_nz = evecs0[:, nz]
H0_inv_half = P_nz @ np.diag(1.0 / np.sqrt(evals0[nz])) @ P_nz.T


def min_rel_eval(Hmat):
    Mrel = H0_inv_half @ Hmat @ H0_inv_half
    # Restrict to nonzero subspace
    Msub = P_nz.T @ Mrel @ P_nz
    e = np.linalg.eigvalsh(Msub)
    return e[0], e[-1]


print(f"=== Full Nonlinear 2DOCP Hessian Comparison on T_{N} ({N_pts} particles) ===")
print("Comparing min eigenvalue of H_0^{-1/2} D^2 H H_0^{-1/2} in LINEAR u vs PLASMON-GAUGE (u_T, tilde_u_L):\n")

# Case 1: Tapered area-preserving rotation (Remark 9.6(2)!)
# Build an exact area-preserving swirl inside B_R on T_10 with large angle delta = 0.25!
cx, cy = np.mean(coords[:, :, 0]), np.mean(coords[:, :, 1])
for delta in [0.10, 0.20, 0.30]:
    # Pure transverse swirl psi(r) = -0.5 * delta * r^2 * exp(-r^2 / (2 R^2))
    R_sw = 3.0
    u_sw = np.zeros((N, N, 2))
    for i in range(N):
        for j in range(N):
            # wrapped distance to center
            dvec = coords[i, j] - np.array([cx, cy])
            frac = M_inv @ dvec
            frac -= np.round(frac)
            dx, dy = M @ frac
            r2 = dx * dx + dy * dy
            fac = delta * math.exp(-r2 / (2.0 * R_sw**2)) * (1.0 - r2 / (2.0 * R_sw**2))
            u_sw[i, j] = np.array([-dy * fac, dx * fac])
    uT_sw, _ = helmholtz_proj(u_sw, k_grid)
    tuL_zero = np.zeros_like(uT_sw)
    Hu, Hg = hessian_in_gauge_coords(uT_sw, tuL_zero, coords, M, M_inv, k_grid)
    lu_min, lu_max = min_rel_eval(Hu)
    lg_min, lg_max = min_rel_eval(Hg)
    print(f"  Swirl rotation delta={delta:.2f} (tilde_u_L=0):  LINEAR min_eval={lu_min:+.5f}  |  GAUGE min_eval={lg_min:+.5f}")

# Case 2: Pure thermal-like random plasmon field tilde_u_L (test Remark 9.6(1) & random div(u_L)!)
rng = np.random.default_rng(123)
for beta in [200.0, 100.0, 50.0, 20.0]:
    # Draw thermal harmonic sample (u_T, tilde_u_L) at inverse temperature beta
    z = rng.standard_normal(np.sum(nz))
    u_sample = (P_nz @ (z / np.sqrt(beta * evals0[nz]))).reshape(N, N, 2)
    uT_s, tuL_s = helmholtz_proj(u_sample, k_grid)
    Hu, Hg = hessian_in_gauge_coords(uT_s, tuL_s, coords, M, M_inv, k_grid)
    lu_min, _ = min_rel_eval(Hu)
    lg_min, _ = min_rel_eval(Hg)
    print(f"  Thermal sample beta={beta:5.1f}:              LINEAR min_eval={lu_min:+.5f}  |  GAUGE min_eval={lg_min:+.5f}")

# Case 3: Pure smooth density compression bump tilde_u_L (div tilde_u_L = -eps in center, +eps outside)
for eps_c in [0.02, 0.05, 0.10, 0.15]:
    # Low-k cosine longitudinal mode: phi(x) = -eps_c / |k|^2 * cos(k.x) => div u_L = eps_c cos(k.x)
    k1 = k_grid[1, 0]
    k1_2 = np.dot(k1, k1)
    tuL_c = np.zeros((N, N, 2))
    for i in range(N):
        for j in range(N):
            tuL_c[i, j] = (eps_c / k1_2) * math.sin(np.dot(k1, coords[i, j])) * k1
    _, tuL_c = helmholtz_proj(tuL_c, k_grid)
    uT_zero = np.zeros_like(tuL_c)
    Hu, Hg = hessian_in_gauge_coords(uT_zero, tuL_c, coords, M, M_inv, k_grid)
    lu_min, _ = min_rel_eval(Hu)
    lg_min, _ = min_rel_eval(Hg)
    print(f"  Compression wave div(u_L)={eps_c:.2f}:          LINEAR min_eval={lu_min:+.5f}  |  GAUGE min_eval={lg_min:+.5f}")
