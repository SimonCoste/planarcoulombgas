#!/usr/bin/env python3
"""Four realizations of a planar Coulomb gas with 64 points.

Samples N points in the disk of area N from the Gibbs law at inverse
temperature beta, then draws them as a 2 by 2 scatter.

    uv run --no-project --with numpy --with matplotlib python experiments/coulomb.py
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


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

    Returns the final positions and the energy recorded along the chain.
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
    if mismatch > 1e-4:
        raise RuntimeError(f"energy gradient disagrees with finite differences ({mismatch})")


def render(path: Path, clouds: list[np.ndarray], energies: list[float], seeds: list[int], beta: float, radius: float) -> None:
    fig, axes = plt.subplots(2, 2, figsize=(8.2, 8.4), dpi=160)
    theta = np.linspace(0.0, 2.0 * np.pi, 400)
    boundary = radius * np.column_stack((np.cos(theta), np.sin(theta)))
    span = radius * 1.08
    for ax, points, energy, seed in zip(axes.ravel(), clouds, energies, seeds):
        ax.plot(boundary[:, 0], boundary[:, 1], color="#b7b7b7", linewidth=0.8)
        ax.scatter(points[:, 0], points[:, 1], s=16, c="#1a1a1a", linewidths=0, zorder=3)
        ax.set_aspect("equal")
        ax.set_xlim(-span, span)
        ax.set_ylim(-span, span)
        ax.set_xticks([])
        ax.set_yticks([])
        for spine in ax.spines.values():
            spine.set_visible(False)
        ax.set_title(f"seed {seed}    energy {energy:.1f}", fontsize=11, pad=6)
    fig.suptitle(
        rf"{len(clouds[0])} points in the disk of area {len(clouds[0])},   $\beta = {beta:g}$",
        fontsize=13,
        y=0.98,
    )
    fig.tight_layout(rect=(0.0, 0.0, 1.0, 0.96))
    fig.savefig(path, dpi=160)
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=64)
    parser.add_argument("--beta", type=float, default=2.0)
    parser.add_argument("--realizations", type=int, default=4)
    parser.add_argument("--steps", type=int, default=40000)
    parser.add_argument("--dt", type=float, default=1e-3)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()

    self_check()
    radius = disk_radius(args.n)
    seeds = [args.seed + k for k in range(args.realizations)]
    clouds = []
    finals = []
    traces = []
    for seed in seeds:
        points, trace = sample_langevin(args.n, args.beta, args.steps, args.dt, seed)
        radial = np.linalg.norm(points, axis=1)
        if np.any(radial > radius * (1.0 + 1e-8)):
            raise RuntimeError(f"a particle left the disk (seed {seed})")
        clouds.append(points)
        finals.append(float(trace[-1]))
        traces.append(trace)
        print(f"seed {seed}  energy {trace[0]:.2f} -> {trace[-1]:.2f}")

    OUT.mkdir(parents=True, exist_ok=True)
    stacked = np.stack(clouds, axis=0)
    np.savez(
        OUT / "realizations.npz",
        x=stacked,
        energy=np.asarray(finals),
        traces=np.stack(traces, axis=0),
        seeds=np.asarray(seeds),
        N=args.n,
        beta=args.beta,
        R=radius,
        steps=args.steps,
        dt=args.dt,
    )
    render(OUT / "realizations.png", clouds, finals, seeds, args.beta, radius)
    print(f"wrote {OUT / 'realizations.png'}")


if __name__ == "__main__":
    main()
