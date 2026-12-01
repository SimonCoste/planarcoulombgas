#!/usr/bin/env python3
"""
Test the operator norm ||(-Delta_Omega)^{-1/2} (div u_L) (-Delta_Omega)^{-1/2}||_op
for i.i.d. N(0, 1) vector field u_L on L x L squares with Dirichlet BC!
Does it grow as O(sqrt(log L)) (NOT O(L) and NOT O(sqrt(L)))?
"""

import math
import numpy as np


def test_div_op_norm(L, n_trials=10, seed=42):
    rng = np.random.default_rng(seed)
    N = L * L
    # Build discrete Dirichlet Laplacian -Delta on L x L grid
    A = np.zeros((N, N))
    def idx(i, j):
        return i * L + j

    for i in range(L):
        for j in range(L):
            u = idx(i, j)
            A[u, u] = 4.0
            for di, dj in [(-1, 0), (1, 0), (0, -1), (0, 1)]:
                ni, nj = i + di, j + dj
                if 0 <= ni < L and 0 <= nj < L:
                    A[u, idx(ni, nj)] = -1.0

    evals, evecs = np.linalg.eigh(A)
    A_inv_half = (evecs / np.sqrt(evals)) @ evecs.T

    norms_div = []
    norms_iid = []
    for _ in range(n_trials):
        # 1) V = div(u_L) where u_L lives on edges of L x L (plus boundary edges)
        ux = rng.standard_normal((L + 1, L))
        uy = rng.standard_normal((L, L + 1))
        V_div = np.zeros(N)
        for i in range(L):
            for j in range(L):
                V_div[idx(i, j)] = (ux[i + 1, j] - ux[i, j]) + (uy[i, j + 1] - uy[i, j])
        M_div = A_inv_half @ (V_div[:, None] * A_inv_half)
        norms_div.append(np.linalg.norm(M_div, ord=2))

        # 2) Contrast: V = i.i.d. white noise (NOT a divergence!)
        V_iid = rng.standard_normal(N)
        M_iid = A_inv_half @ (V_iid[:, None] * A_inv_half)
        norms_iid.append(np.linalg.norm(M_iid, ord=2))

    return np.mean(norms_div), np.std(norms_div), np.mean(norms_iid)


print("L  | mean ||(-Delta)^{-1/2} (div u_L) (-Delta)^{-1/2}||_op | / sqrt(log L) | contrast: i.i.d. V (grows ~ L!)")
for L in [6, 10, 16, 24, 32, 44]:
    m_div, s_div, m_iid = test_div_op_norm(L, n_trials=8)
    print(f"{L:2d} | {m_div:8.4f} +/- {s_div:6.4f}                            | {m_div / math.sqrt(math.log(L)):8.4f}      | {m_iid:8.4f} (ratio/L={m_iid/L:.3f})")
