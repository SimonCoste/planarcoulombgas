#!/usr/bin/env python3
"""Neutralized potential of a small planar Coulomb gas.

Samples N points in the disk of area N from the Gibbs law at inverse
temperature beta, then plots the electric potential of the points against
the uniform background. The delivered figure is N = 32, beta = 2.

Run, if plotly is not installed on the default interpreter:

    uv run --no-project --with numpy --with matplotlib --with plotly \
        python illustrations/coulomb32.py
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path


def _prefer_matching_matplotlib() -> None:
    """Drop Debian's mpl_toolkits when another Matplotlib is installed.

    A system .pth file pins mpl_toolkits to the distro copy. That copy does
    not match a newer Matplotlib, and the 3D projection then fails to import.
    """
    entries = [entry for entry in sys.path if entry]
    newer = any(
        (Path(entry) / "matplotlib" / "__init__.py").is_file() and "dist-packages" not in entry
        for entry in entries
    )
    if not newer:
        return
    for name in list(sys.modules):
        if name == "mpl_toolkits" or name.startswith("mpl_toolkits."):
            del sys.modules[name]
    sys.path[:] = [
        entry
        for entry in sys.path
        if not (
            entry
            and "dist-packages" in entry
            and (Path(entry) / "mpl_toolkits" / "__init__.py").is_file()
        )
    ]


_prefer_matching_matplotlib()

import matplotlib

matplotlib.use("Agg")
import matplotlib.cm as cm
import matplotlib.pyplot as plt
import numpy as np
import plotly.graph_objects as go
from matplotlib.colors import LightSource, Normalize


ROOT = Path(__file__).resolve().parent
OUT = ROOT / "out"


def disk_radius(n: int) -> float:
    return float(np.sqrt(n / np.pi))


def pair_energy(x: np.ndarray) -> float:
    """Coulomb energy up to an additive constant: pairs plus the quadratic well."""
    diff = x[:, None, :] - x[None, :, :]
    dist = np.linalg.norm(diff, axis=-1)
    upper = np.triu_indices(len(x), k=1)
    return float(np.sum(-np.log(dist[upper])) + (np.pi / 2.0) * np.sum(x * x))


def energy_gradient(x: np.ndarray) -> np.ndarray:
    """Gradient of the Coulomb energy. Repulsion plus the confining well."""
    diff = x[:, None, :] - x[None, :, :]
    dist2 = np.sum(diff * diff, axis=-1)
    np.fill_diagonal(dist2, np.inf)
    repulsion = -np.sum(diff / dist2[..., None], axis=1)
    return repulsion + np.pi * x


def reflect_disk(x: np.ndarray, radius: float) -> np.ndarray:
    """Fold points that left the disk back across the boundary."""
    y = x.copy()
    radial = np.linalg.norm(y, axis=1)
    for _ in range(4):
        outside = radial > radius
        if not np.any(outside):
            return y
        scale = (2.0 * radius - radial[outside]) / radial[outside]
        y[outside] *= scale[:, None]
        radial = np.linalg.norm(y, axis=1)
    outside = radial > radius
    y[outside] *= (radius * (1.0 - 1e-12) / radial[outside])[:, None]
    return y


def initial_points(n: int, radius: float, rng: np.random.Generator) -> np.ndarray:
    """Uniform points in a slightly smaller disk, kept a little apart."""
    points = np.empty((n, 2))
    filled = 0
    guard = 0
    minimum = 0.35
    while filled < n:
        theta = 2.0 * np.pi * rng.random()
        radial = radius * np.sqrt(rng.random()) * 0.96
        candidate = radial * np.array([np.cos(theta), np.sin(theta)])
        if filled == 0 or np.min(np.linalg.norm(points[:filled] - candidate, axis=1)) > minimum:
            points[filled] = candidate
            filled += 1
        guard += 1
        if guard > 20000 and minimum > 0.2:
            minimum *= 0.9
            guard = 0
    return points


def sample_langevin(
    n: int,
    beta: float,
    steps: int,
    dt: float,
    seed: int,
) -> tuple[np.ndarray, np.ndarray]:
    """Overdamped Langevin for e^{-beta H}, reflected inside the disk.

    Returns the final positions and the energy recorded every record_every steps.
    """
    rng = np.random.default_rng(seed)
    radius = disk_radius(n)
    x = initial_points(n, radius, rng)
    noise_scale = np.sqrt(2.0 / beta * dt)
    record_every = max(steps // 12, 1)
    energies = []
    step_cap = 0.12
    for step in range(steps):
        drift = -energy_gradient(x) * dt
        length = np.linalg.norm(drift, axis=1, keepdims=True)
        too_long = length[:, 0] > step_cap
        drift[too_long] *= step_cap / length[too_long]
        x = reflect_disk(x + drift + noise_scale * rng.normal(size=x.shape), radius)
        if step % record_every == 0 or step == steps - 1:
            energies.append(pair_energy(x))
    return x, np.asarray(energies)


def background_potential(x: np.ndarray, y: np.ndarray, n: int) -> np.ndarray:
    """Potential of the uniform disk of mass n and density one. Kernel -log."""
    radius = disk_radius(n)
    radius2 = x * x + y * y
    inside = radius2 <= radius * radius
    potential = np.empty(radius2.shape, dtype=float)
    potential[inside] = n / 2.0 - n * np.log(radius) - (np.pi / 2.0) * radius2[inside]
    outside = ~inside
    potential[outside] = -n * np.log(np.sqrt(radius2[outside]))
    return potential


def neutralized_potential(
    grid_x: np.ndarray,
    grid_y: np.ndarray,
    points: np.ndarray,
) -> np.ndarray:
    """Potential of the points minus the uniform background. Peaks at particles."""
    potential = -background_potential(grid_x, grid_y, len(points))
    for px, py in points:
        distance = np.hypot(grid_x - px, grid_y - py)
        potential += -np.log(np.maximum(distance, 1e-12))
    return potential


def display_limits(potential: np.ndarray) -> tuple[float, float]:
    """Clip the logarithmic tips so the landscape between particles stays visible."""
    low = float(np.min(potential))
    high = float(np.quantile(potential, 0.995))
    if high <= low:
        high = low + 1.0
    return low, high


def peak_heights(
    grid_x: np.ndarray,
    grid_y: np.ndarray,
    shown: np.ndarray,
    points: np.ndarray,
) -> np.ndarray:
    """Height of the drawn surface at each particle, so markers sit on the peaks."""
    spacing = float(grid_x[0, 1] - grid_x[0, 0])
    window = (1.8 * spacing) ** 2
    heights = np.empty(len(points))
    for index, (px, py) in enumerate(points):
        near = (grid_x - px) ** 2 + (grid_y - py) ** 2 <= window
        heights[index] = float(np.max(shown[near]))
    return heights


def self_check() -> None:
    rng = np.random.default_rng(0)
    points = initial_points(6, disk_radius(6), rng)
    analytic = energy_gradient(points)
    numeric = np.empty_like(points)
    step = 1e-6
    for i in range(len(points)):
        for k in range(2):
            shifted = points.copy()
            shifted[i, k] += step
            numeric[i, k] = (pair_energy(shifted) - pair_energy(points)) / step
    mismatch = np.max(np.abs(analytic - numeric))
    if mismatch > 1e-5:
        raise RuntimeError(f"energy gradient disagrees with finite differences ({mismatch})")

    # One particle at the origin: the background cancels it everywhere outside.
    n = 1
    radius = disk_radius(n)
    probe = np.array([2.0 * radius, 0.0])
    lone = neutralized_potential(probe[:1], probe[1:], np.zeros((1, 2)))
    if abs(float(lone[0])) > 1e-9:
        raise RuntimeError("a centered unit charge is not cancelled outside the disk")

    # Laplacian of the disk potential is -2π inside and 0 outside.
    span = np.linspace(-1.5 * radius, 1.5 * radius, 401)
    gx, gy = np.meshgrid(span, span, indexing="xy")
    field = background_potential(gx, gy, n)
    h = span[1] - span[0]
    lap = (
        field[1:-1, 2:] + field[1:-1, :-2] + field[2:, 1:-1] + field[:-2, 1:-1] - 4.0 * field[1:-1, 1:-1]
    ) / h**2
    cx, cy = gx[1:-1, 1:-1], gy[1:-1, 1:-1]
    interior = cx**2 + cy**2 < (0.7 * radius) ** 2
    exterior = cx**2 + cy**2 > (1.3 * radius) ** 2
    if abs(float(np.mean(lap[interior])) + 2.0 * np.pi) > 0.05:
        raise RuntimeError("disk potential has the wrong Laplacian inside")
    if abs(float(np.mean(lap[exterior]))) > 0.05:
        raise RuntimeError("disk potential is not harmonic outside")


def render_png(
    path: Path,
    grid_x: np.ndarray,
    grid_y: np.ndarray,
    shown: np.ndarray,
    points: np.ndarray,
    heights: np.ndarray,
    low: float,
    high: float,
    radius: float,
    beta: float,
) -> None:
    colormap = matplotlib.colormaps["magma"]
    light = LightSource(azdeg=315, altdeg=38)
    spacing = float(grid_x[0, 1] - grid_x[0, 0])
    shaded = np.asarray(
        light.shade(
            shown,
            cmap=colormap,
            vert_exag=0.85,
            blend_mode="soft",
            vmin=low,
            vmax=high,
            dx=spacing,
            dy=spacing,
        ),
        dtype=float,
    )
    if shaded.max() > 1.5:
        shaded = shaded / 255.0
    # Paint the disk boundary into the surface so it follows the depth of the mesh.
    radial = np.sqrt(grid_x**2 + grid_y**2)
    shaded[np.abs(radial - radius) < 0.55 * spacing, :3] = 0.12
    norm = Normalize(vmin=low, vmax=high)
    marker_z = heights

    fig = plt.figure(figsize=(11.4, 5.15), dpi=160)
    views = ((34, -62, "Oblique view"), (22, 48, "Low view"))
    axes = []
    span = float(grid_x[0, -1])
    for index, (elev, azim, title) in enumerate(views):
        ax = fig.add_subplot(1, 2, index + 1, projection="3d")
        axes.append(ax)
        ax.plot_surface(
            grid_x,
            grid_y,
            shown,
            facecolors=shaded,
            linewidth=0,
            antialiased=False,
            shade=False,
            rcount=shown.shape[0],
            ccount=shown.shape[1],
        )
        ax.scatter(
            points[:, 0],
            points[:, 1],
            marker_z,
            s=16,
            c="black",
            depthshade=False,
            linewidths=0.4,
            edgecolors="white",
            zorder=5,
        )
        ax.view_init(elev=elev, azim=azim)
        ax.set_proj_type("persp", focal_length=0.75)
        ax.set_xlim(-span, span)
        ax.set_ylim(-span, span)
        ax.set_zlim(low, high + 0.04 * (high - low))
        ax.set_box_aspect((1.0, 1.0, 0.52))
        ax.set_xlabel(r"$x$", labelpad=-2)
        ax.set_ylabel(r"$y$", labelpad=-2)
        ax.set_zlabel(r"$\varphi$", labelpad=0)
        ax.set_title(title, pad=2, fontsize=11)
        ax.tick_params(labelsize=8, pad=-1)
        for pane in (ax.xaxis.pane, ax.yaxis.pane, ax.zaxis.pane):
            pane.fill = False
            pane.set_edgecolor("#d0d0d0")
        ax.grid(False)

    fig.suptitle(
        rf"Neutralized potential of a {len(points)}-particle Coulomb gas,   $\beta = {beta:g}$",
        fontsize=13,
        y=0.98,
    )
    colorbar = fig.colorbar(
        cm.ScalarMappable(norm=norm, cmap=colormap),
        ax=axes,
        shrink=0.72,
        pad=0.02,
        fraction=0.03,
    )
    colorbar.set_label(r"$\varphi$", fontsize=11)
    fig.subplots_adjust(left=0.0, right=0.92, bottom=0.02, top=0.90, wspace=0.06)
    fig.savefig(path, dpi=160)
    plt.close(fig)


def render_html(
    path: Path,
    xs: np.ndarray,
    ys: np.ndarray,
    shown: np.ndarray,
    points: np.ndarray,
    heights: np.ndarray,
    low: float,
    high: float,
    radius: float,
    beta: float,
) -> None:
    angles = np.linspace(0.0, 2.0 * np.pi, 240)
    boundary = neutralized_potential(radius * np.cos(angles), radius * np.sin(angles), points)
    surface = go.Surface(
        x=xs,
        y=ys,
        z=shown,
        colorscale="Magma",
        cmin=low,
        cmax=high,
        colorbar=dict(title=dict(text="φ", side="right"), thickness=16, len=0.75),
        lighting=dict(ambient=0.52, diffuse=0.78, specular=0.28, roughness=0.52, fresnel=0.12),
        lightposition=dict(x=100, y=-80, z=180),
        contours=dict(
            z=dict(show=True, start=low, end=high, size=(high - low) / 14.0, usecolormap=True, width=1, project_z=False)
        ),
        hovertemplate="x = %{x:.2f}<br>y = %{y:.2f}<br>φ = %{z:.2f}<extra></extra>",
        showscale=True,
    )
    rim = go.Scatter3d(
        x=radius * np.cos(angles),
        y=radius * np.sin(angles),
        z=np.clip(boundary, low, high),
        mode="lines",
        line=dict(color="#1a1a1a", width=4),
        name="disk",
        hoverinfo="skip",
    )
    particles = go.Scatter3d(
        x=points[:, 0],
        y=points[:, 1],
        z=heights,
        mode="markers",
        marker=dict(size=3.5, color="black", line=dict(color="white", width=1)),
        name="particles",
        hovertemplate="particle<br>x = %{x:.2f}<br>y = %{y:.2f}<extra></extra>",
    )
    span = float(xs[-1])
    figure = go.Figure(data=[surface, rim, particles])
    figure.update_layout(
        title=dict(
            text=f"Neutralized potential of a {len(points)}-particle Coulomb gas,  β = {beta:g}",
            x=0.02,
            xanchor="left",
        ),
        scene=dict(
            xaxis_title="x",
            yaxis_title="y",
            zaxis_title="φ",
            xaxis=dict(range=[-span, span]),
            yaxis=dict(range=[-span, span]),
            zaxis=dict(range=[low, high]),
            aspectmode="manual",
            aspectratio=dict(x=1, y=1, z=0.52),
            camera=dict(eye=dict(x=1.35, y=-1.55, z=0.82)),
            bgcolor="white",
        ),
        margin=dict(l=0, r=0, t=48, b=0),
        paper_bgcolor="white",
        legend=dict(orientation="h", y=0.02, x=0.02),
    )
    figure.write_html(path, include_plotlyjs=True, full_html=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=32)
    parser.add_argument("--beta", type=float, default=2.0)
    parser.add_argument("--steps", type=int, default=60000)
    parser.add_argument("--dt", type=float, default=1e-3)
    parser.add_argument("--grid", type=int, default=181)
    parser.add_argument("--seed", type=int, default=4)
    args = parser.parse_args()

    self_check()
    points, energies = sample_langevin(args.n, args.beta, args.steps, args.dt, args.seed)
    radius = disk_radius(args.n)
    radial = np.linalg.norm(points, axis=1)
    if np.any(radial > radius * (1 + 1e-8)):
        raise RuntimeError("a particle left the disk")

    margin = radius + 1.25
    xs = np.linspace(-margin, margin, args.grid)
    ys = np.linspace(-margin, margin, args.grid)
    grid_x, grid_y = np.meshgrid(xs, ys, indexing="xy")
    potential = neutralized_potential(grid_x, grid_y, points)
    low, high = display_limits(potential)
    shown = np.clip(potential, low, high)
    heights = peak_heights(grid_x, grid_y, shown, points)

    OUT.mkdir(parents=True, exist_ok=True)
    stem = OUT / f"coulomb{args.n}"
    np.savez(
        stem.with_suffix(".npz"),
        x=points,
        energy_trace=energies,
        N=args.n,
        beta=args.beta,
        R=radius,
        seed=args.seed,
    )
    render_png(stem.with_suffix(".png"), grid_x, grid_y, shown, points, heights, low, high, radius, args.beta)
    render_html(stem.with_suffix(".html"), xs, ys, shown, points, heights, low, high, radius, args.beta)

    separation = np.linalg.norm(points[:, None, :] - points[None, :, :], axis=-1)
    np.fill_diagonal(separation, np.inf)
    print(
        f"N={args.n}  beta={args.beta:g}  R={radius:.4f}  "
        f"energy {energies[0]:.2f} -> {energies[-1]:.2f}  "
        f"min distance {separation.min():.3f}  "
        f"phi in [{potential.min():.2f}, {potential.max():.2f}]  "
        f"shown [{low:.2f}, {high:.2f}]"
    )


if __name__ == "__main__":
    main()
