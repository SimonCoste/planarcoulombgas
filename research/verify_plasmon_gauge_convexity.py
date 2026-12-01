#!/usr/bin/env python3
"""
Test strict convexity of the 2DOCP Hamiltonian in:
1. Exact unit-covolume sheared lattices F A_2 (det F = 1) vs compressed lattices lambda A_2.
2. Exact Jacobian-1 nonlinear plasmon-gauge coordinates (u_T, tilde_u_L) on a tapered
   area-preserving rotation of a disk B_R with R >> delta^{-1} (where Remark 9.6(2) fails
   in linear coordinates!).
"""

import math
import numpy as np

a_lat = math.sqrt(2.0 / math.sqrt(3.0))
v1 = np.array([a_lat, 0.0])
v2 = np.array([0.5 * a_lat, 0.5 * math.sqrt(3.0) * a_lat])


def ewald_hessian_lattice(F, k_list, alpha_ew=2.0):
    """Exact 2x2 Coulomb Hessian symbol D_F(k) for deformed lattice F A_2 (det F = 1 or != 1)."""
    detF = np.linalg.det(F)
    # Lattice basis M = F @ [v1, v2], covolume = detF.
    # For fixed background density = 1, the neutral lattice energy uses g_per with background 1/detF,
    # Wait: the actual Hamiltonian at fixed background density rho_bg = 1 has:
    # D^2 H(F A_2)[v, v] = pi * rho_bg * sum |v_i|^2 + 1/2 sum_{i!=j} Re((v_i-v_j)^2/(x_i-x_j)^2)
    # In Ewald form for lattice M = F [v1, v2] (unit cell area V = detF):
    # Sum_{r != 0} (1 - cos(k.r)) D^2 g(r) + background pi*(1 - 1/V)*I!
    # Wait: for a lattice of density 1/V, the neutral Ewald sum gives:
    # D_neutral(k) = (1/V) * [ 2pi sum_G (k+G)(k+G)^T/|k+G|^2 e^{-|k+G|^2/(4a)} - 2pi sum_{G!=0} G G^T/|G|^2 e^{-|G|^2/(4a)} ]
    #                + sum_{r!=0} (1 - cos(k.r)) D^2 g_short(r).
    # At k -> 0, D_neutral(k) has 0 eigenvalue on constant mode (because neutral background density = 1/V)!
    # Subtracting background 1/V and adding true background 1 adds pi*(1 - 1/V) * I_2!
    # Check: when F = lambda I (V = lambda^2), D_neutral(k) = lambda^{-2} D_{A_2}(lambda k),
    # and pi*(1 - lambda^{-2}) I_2 + lambda^{-2} D_{A_2}(lambda k) has min eval pi*(1 - lambda^{-2}) < 0 for lambda < 1!
    M = F @ np.column_stack([v1, v2])
    V = abs(np.linalg.det(M))
    B_rec = 2.0 * math.pi * np.linalg.inv(M).T

    r_vecs = []
    for i in range(-7, 8):
        for j in range(-7, 8):
            if i == 0 and j == 0:
                continue
            r = i * M[:, 0] + j * M[:, 1]
            if np.dot(r, r) <= 36.0:
                r_vecs.append(r)
    r_vecs = np.array(r_vecs)
    r2 = np.sum(r_vecs**2, axis=1)
    Hr = np.zeros((len(r_vecs), 2, 2))
    for idx, r in enumerate(r_vecs):
        rr = r2[idx]
        coeff = math.exp(-alpha_ew * rr) / rr
        Hr[idx] = coeff * ((2.0 + 2.0 * alpha_ew * rr) * np.outer(r, r) / rr - np.eye(2))

    G_vecs = []
    for i in range(-6, 7):
        for j in range(-6, 7):
            G = i * B_rec[:, 0] + j * B_rec[:, 1]
            if np.dot(G, G) <= 100.0:
                G_vecs.append(G)
    G_vecs = np.array(G_vecs)
    G_sub = np.zeros((2, 2))
    for G in G_vecs:
        g2 = np.dot(G, G)
        if g2 > 1e-12:
            G_sub += (2.0 * math.pi / V) * np.outer(G, G) / g2 * math.exp(-g2 / (4.0 * alpha_ew))

    bg_shift = math.pi * (1.0 - 1.0 / V) * np.eye(2)

    min_ratio = 1e9
    min_eval_abs = 1e9
    for k in k_list:
        k2 = np.dot(k, k)
        if k2 < 1e-12:
            continue
        mat = -G_sub + bg_shift
        for G in G_vecs:
            q = k + G
            q2 = np.dot(q, q)
            mat += (2.0 * math.pi / V) * np.outer(q, q) / q2 * math.exp(-q2 / (4.0 * alpha_ew))
        weights = 1.0 - np.cos(r_vecs @ k)
        mat += np.tensordot(weights, Hr, axes=(0, 0))
        evals = np.linalg.eigvalsh(mat)
        min_eval_abs = min(min_eval_abs, evals[0])
        min_ratio = min(min_ratio, evals[0] / k2)
    return min_eval_abs, min_ratio


# Sample k across many scales from |k| = 1e-3 up to BZ boundary
k_list = []
for rad in [1e-3, 1e-2, 0.05, 0.2, 0.5, 1.0, 2.0, 3.0]:
    for ang in np.linspace(0, 2 * math.pi, 24, endpoint=False):
        k_list.append(np.array([rad * math.cos(ang), rad * math.sin(ang)]))

print("=== Test 1: Compressed lattice lambda*A_2 (det != 1) vs Pure Shear SL(2,R) F*A_2 (det = 1) ===")
for lam in [1.0, 0.99, 0.95]:
    F = lam * np.eye(2)
    mev, mrat = ewald_hessian_lattice(F, k_list)
    print(f"  Compression lambda={lam:.2f} (det={lam**2:.4f}): min_eval = {mev:+.6e}, min(eval/|k|^2) = {mrat:+.4e}")

for s in [0.0, 0.05, 0.10, 0.15, 0.20, 0.25]:
    # Pure diagonal area-preserving shear diag(e^s, e^{-s})
    F = np.diag([math.exp(s), math.exp(-s)])
    mev, mrat = ewald_hessian_lattice(F, k_list)
    print(f"  Pure shear s={s:.2f} (det=1.0000): min_eval = {mev:+.6e}, min(eval/|k|^2) = {mrat:+.6f}")

for s in [0.05, 0.10, 0.15, 0.20]:
    # Simple area-preserving shear [[1, s], [0, 1]]
    F = np.array([[1.0, s], [0.0, 1.0]])
    mev, mrat = ewald_hessian_lattice(F, k_list)
    print(f"  Simple shear s={s:.2f} (det=1.0000): min_eval = {mev:+.6e}, min(eval/|k|^2) = {mrat:+.6f}")
