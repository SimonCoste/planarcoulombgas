"""Test circular grain-boundary energy and grain-rotation Peierls repair in the 2DOCP."""
import ctypes
from pathlib import Path
import subprocess
import tempfile
import numpy as np
from scipy.optimize import minimize

height = np.sqrt(3) / 2
spacing = 1.0 / np.sqrt(height)
basis = spacing * np.array([[1.0, 0.0], [0.5, height]])

temporary = tempfile.TemporaryDirectory()
library = Path(temporary.name) / "green.so"
subprocess.run(
    ["c++", "-std=c++17", "-O3", "-shared", "-fPIC",
     str(Path(__file__).with_name("melting_kernel.cpp")), "-o", str(library)],
    check=True,
)
kernel = ctypes.CDLL(str(library))
arr = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
kernel.total.argtypes = [ctypes.c_int, arr, ctypes.c_double, arr]
kernel.total.restype = ctypes.c_double


def lattice(n):
    return (np.indices((n, n)).reshape(2, -1).T - n // 2) @ basis


def total(x, n):
    x = np.ascontiguousarray(x, dtype=np.float64)
    grad = np.empty_like(x)
    return kernel.total(len(x), x, n * spacing, grad), grad


def relax(seed, fixed, n, maxiter=400):
    def obj(flat):
        x = seed.copy()
        x[~fixed] = flat.reshape(-1, 2)
        val, grad = total(x, n)
        return val, grad[~fixed].ravel()
    res = minimize(
        obj, seed[~fixed].ravel(), method="L-BFGS-B", jac=True,
        options={"gtol": 1e-6, "ftol": 1e-14, "maxiter": maxiter, "maxcor": 18},
    )
    x = seed.copy()
    x[~fixed] = res.x.reshape(-1, 2)
    return x, res.fun, float(np.max(np.abs(res.jac)))


def test_circular_grain(n=24, theta_deg=30.0, radii=(3.0, 4.5, 6.0, 7.5)):
    x0 = lattice(n)
    e0, _ = total(x0, n)
    theta = np.deg2rad(theta_deg)
    c, s = np.cos(theta), np.sin(theta)
    rot = np.array([[c, -s], [s, c]])
    r_dist = np.linalg.norm(x0, axis=1) / spacing
    print(f"=== Circular grain on T_{n}, theta={theta_deg} deg ===")
    for R in radii:
        x = x0.copy()
        inside = r_dist < R
        x[inside] = x0[inside] @ rot.T
        # Relax only particles in a collar around R (keep core & far exterior pinned first, then relax all unpinned)
        fixed_core = (r_dist < R - 1.5) | (r_dist > R + 3.0)
        x_rel, e_rel, g_err = relax(x, fixed_core, n, maxiter=300)
        dE_col = e_rel - e0
        # Now relax ALL particles except a small central anchor (r < R - 2.0) to prevent grain from rotating back
        fixed_anchor = (r_dist < max(1.5, R - 2.0)) | (r_dist > n / 2 - 1.5)
        x_full, e_full, g_full = relax(x_rel, fixed_anchor, n, maxiter=300)
        dE_full = e_full - e0
        perim = 2 * np.pi * R * spacing
        print(
            f"R={R:4.1f}a (N_in={inside.sum():3d}, perim={perim:5.2f}): "
            f"dE_col={dE_col:.5f} (gamma={dE_col/perim:.5f}), "
            f"dE_full={dE_full:.5f} (gamma={dE_full/perim:.5f}), max|g|={g_full:.1e}",
            flush=True,
        )


if __name__ == "__main__":
    test_circular_grain(n=24, theta_deg=30.0, radii=(3.0, 4.5, 6.0, 7.5))
    test_circular_grain(n=24, theta_deg=15.0, radii=(3.0, 4.5, 6.0, 7.5))
