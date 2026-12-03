#!/usr/bin/env python3
"""Equipotentials of a 50-point planar Coulomb gas.

Samples N points in the disk of area N from the Gibbs law at inverse
temperature beta, then draws the level lines of the neutralized potential:
the logarithmic potential of the points, with the uniform background on
the disk removed. The background is what keeps the rings around every
particle on one footing; without it the monopole is a stack of circles
and the petals disappear. Black strokes on a white ground. The plate is
twice as wide as it is tall, and each particle is a small circle.
The delivered plate is N = 50, beta = 2.

    python illustrations/level_lines.py
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Circle, PathPatch
from matplotlib.path import Path as CurvePath
from scipy.interpolate import splprep, splev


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
    """Overdamped Langevin for e^{-beta H}, reflected inside the disk."""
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


def min_distance(points: np.ndarray) -> float:
    separation = np.linalg.norm(points[:, None, :] - points[None, :, :], axis=-1)
    np.fill_diagonal(separation, np.inf)
    return float(separation.min())


def bare_potential(grid_x: np.ndarray, grid_y: np.ndarray, points: np.ndarray) -> np.ndarray:
    """Potential of the points alone. Kernel -log, peaks at the particles."""
    potential = np.zeros(grid_x.shape, dtype=float)
    for px, py in points:
        potential -= np.log(np.maximum(np.hypot(grid_x - px, grid_y - py), 1e-8))
    return potential


def background_potential(grid_x: np.ndarray, grid_y: np.ndarray, n: int) -> np.ndarray:
    """Potential of the uniform disk of mass n and density one. Kernel -log."""
    radius = disk_radius(n)
    radius2 = grid_x * grid_x + grid_y * grid_y
    inside = radius2 <= radius * radius
    potential = np.empty(radius2.shape, dtype=float)
    potential[inside] = n / 2.0 - n * np.log(radius) - (np.pi / 2.0) * radius2[inside]
    outside = ~inside
    potential[outside] = -n * np.log(np.sqrt(np.maximum(radius2[outside], 1e-12)))
    return potential


def neutralized_potential(grid_x: np.ndarray, grid_y: np.ndarray, points: np.ndarray) -> np.ndarray:
    """Points minus the uniform background. Peaks at the particles."""
    return bare_potential(grid_x, grid_y, points) - background_potential(grid_x, grid_y, len(points))


def regular_part(points: np.ndarray) -> np.ndarray:
    """Neutralized potential at each particle, with its own logarithm removed."""
    diff = points[:, None, :] - points[None, :, :]
    dist = np.linalg.norm(diff, axis=-1)
    np.fill_diagonal(dist, 1.0)
    n = len(points)
    radius = disk_radius(n)
    background = n / 2.0 - n * np.log(radius) - (np.pi / 2.0) * np.sum(points * points, axis=1)
    return -np.sum(np.log(dist), axis=1) - background


def hole_radius(points: np.ndarray, radius: float) -> float:
    """Largest empty radius inside the bulk of the droplet."""
    span = np.linspace(-0.95 * radius, 0.95 * radius, 90)
    grid_x, grid_y = np.meshgrid(span, span, indexing="xy")
    inside = grid_x**2 + grid_y**2 <= (0.95 * radius) ** 2
    nearest = np.min(
        np.hypot(grid_x[..., None] - points[:, 0], grid_y[..., None] - points[:, 1]),
        axis=-1,
    )
    return float(nearest[inside].max())


def dedupe(points: np.ndarray) -> np.ndarray:
    if len(points) < 2:
        return points
    keep = np.ones(len(points), dtype=bool)
    keep[1:] = np.linalg.norm(np.diff(points, axis=0), axis=1) > 1e-8
    return points[keep]


def arc_length(points: np.ndarray, closed: bool) -> float:
    if len(points) < 2:
        return 0.0
    chain = np.vstack([points, points[0]]) if closed else points
    return float(np.linalg.norm(np.diff(chain, axis=0), axis=1).sum())


def catmull_beziers(points: np.ndarray, closed: bool) -> list[tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]]:
    """Cubic segments that pass through `points` with a continuous tangent."""
    knots = points[:-1] if closed and np.linalg.norm(points[0] - points[-1]) <= 1e-8 else points
    count = len(knots)
    segments = []
    last = count if closed else count - 1
    for index in range(last):
        if closed:
            p0 = knots[(index - 1) % count]
            p1 = knots[index]
            p2 = knots[(index + 1) % count]
            p3 = knots[(index + 2) % count]
        else:
            p0 = knots[max(index - 1, 0)]
            p1 = knots[index]
            p2 = knots[min(index + 1, count - 1)]
            p3 = knots[min(index + 2, count - 1)]
        segments.append((p1, p1 + (p2 - p0) / 6.0, p2 - (p3 - p1) / 6.0, p2))
    return segments


def smooth_curve(path: np.ndarray, spacing: float) -> tuple[list[tuple[np.ndarray, ...]], bool]:
    """Replace a marching-squares polyline by a short chain of cubic arcs."""
    closed = float(np.linalg.norm(path[0] - path[-1])) <= 1e-6
    knots = dedupe(path[:-1] if closed else path)
    if len(knots) < 4:
        return catmull_beziers(path, closed), closed
    length = arc_length(knots, closed)
    if length < 0.04:
        return [], closed
    samples = max(int(round(length / spacing)), 12 if closed else 4)
    try:
        tck, _ = splprep(knots.T, s=(0.007 ** 2) * len(knots), per=int(closed), k=3)
        parameter = np.linspace(0.0, 1.0, samples, endpoint=not closed)
        sampled = np.column_stack(splev(parameter, tck))
    except (ValueError, TypeError):
        sampled = knots
    if not closed:
        sampled[0] = knots[0]
        sampled[-1] = knots[-1]
    elif np.linalg.norm(sampled[0] - sampled[-1]) > 1e-8:
        sampled = np.vstack([sampled, sampled[0]])
    return catmull_beziers(sampled, closed), closed


def contour_curves(
    xs: np.ndarray,
    ys: np.ndarray,
    potential: np.ndarray,
    levels: np.ndarray,
    spacing: float,
) -> list[tuple[list[tuple[np.ndarray, ...]], bool, float]]:
    """Level lines of `potential`, smoothed and clipped to the window.

    Each curve keeps the level it was drawn at, so the outer arcs can be
    painted lighter than the small rings.
    """
    figure, axes = plt.subplots()
    drawn = axes.contour(xs, ys, potential, levels=levels)
    grouped = list(zip(drawn.levels, drawn.allsegs))
    plt.close(figure)

    x_min, x_max = float(xs[0]), float(xs[-1])
    y_min, y_max = float(ys[0]), float(ys[-1])
    curves = []
    for level, segments_at_level in grouped:
        for segment in segments_at_level:
            if len(segment) < 3:
                continue
            path = np.asarray(segment, dtype=float)
            path[:, 0] = np.clip(path[:, 0], x_min, x_max)
            path[:, 1] = np.clip(path[:, 1], y_min, y_max)
            pieces, closed = smooth_curve(path, spacing)
            if pieces:
                curves.append((pieces, closed, float(level)))
    return curves


def level_color(level: float, low: float, high: float) -> tuple[float, float, float]:
    """Light gray on the large outer lines, dark gray on the small rings."""
    if high <= low:
        shade = 0.25
    else:
        place = float(np.clip((level - low) / (high - low), 0.0, 1.0))
        shade = 0.60 - 0.44 * place
    return (shade, shade, shade)


def hex_color(color: tuple[float, float, float]) -> str:
    return "#" + "".join(f"{int(round(channel * 255)):02x}" for channel in color)


def straight_beziers(points: np.ndarray, closed: bool) -> list[tuple[np.ndarray, ...]]:
    """Cubics that run straight along the polyline. Used for the frame."""
    knots = points[:-1] if closed and np.linalg.norm(points[0] - points[-1]) <= 1e-8 else points
    count = len(knots)
    segments = []
    last = count if closed else count - 1
    for index in range(last):
        start = knots[index]
        end = knots[(index + 1) % count]
        segments.append((start, start + (end - start) / 3.0, start + 2.0 * (end - start) / 3.0, end))
    return segments


def frame_segments(half_x: float, half_y: float) -> list[tuple[np.ndarray, ...]]:
    corners = np.array(
        [[-half_x, -half_y], [half_x, -half_y], [half_x, half_y], [-half_x, half_y], [-half_x, -half_y]]
    )
    return straight_beziers(corners, closed=True)


def svg_path(segments: list[tuple[np.ndarray, ...]], closed: bool) -> str:
    start = segments[0][0]
    parts = [f"M{start[0]:.3f},{start[1]:.3f}"]
    for _, control_1, control_2, end in segments:
        parts.append(
            f"C{control_1[0]:.3f},{control_1[1]:.3f} {control_2[0]:.3f},{control_2[1]:.3f} "
            f"{end[0]:.3f},{end[1]:.3f}"
        )
    if closed:
        parts.append("Z")
    return " ".join(parts)


def write_svg(
    path: Path,
    curves: list[tuple[list[tuple[np.ndarray, ...]], bool, float]],
    half_x: float,
    half_y: float,
    stroke: float,
    particles: np.ndarray,
    mark: float,
    low: float,
    high: float,
) -> None:
    """Cubic level lines, a rectangular frame, and a circle on each particle."""
    width = 2.0 * half_x
    height = 2.0 * half_y
    # The plate is five inches tall when drawn, then scaled onto the page.
    stroke_width = stroke * height / 360.0
    body = "\n".join(
        f'    <path d="{svg_path(segments, closed)}" stroke="{hex_color(level_color(level, low, high))}"/>'
        for segments, closed, level in curves
    )
    circles = "\n".join(
        f'    <circle cx="{px:.3f}" cy="{py:.3f}" r="{mark:.3f}" fill="#ffffff" stroke="#8a1418"/>'
        for px, py in particles
    )
    path.write_text(
        "\n".join(
            [
                '<?xml version="1.0" encoding="UTF-8"?>',
                (
                    f'<svg xmlns="http://www.w3.org/2000/svg" '
                    f'viewBox="{-half_x:.3f} {-half_y:.3f} {width:.3f} {height:.3f}">'
                ),
                (
                    f'  <rect x="{-half_x:.3f}" y="{-half_y:.3f}" '
                    f'width="{width:.3f}" height="{height:.3f}" fill="#ffffff"/>'
                ),
                (
                    f'  <g fill="none" stroke-width="{stroke_width:.4f}" '
                    'stroke-linejoin="round" stroke-linecap="round" transform="scale(1,-1)">'
                ),
                body,
                f'    <path d="{svg_path(frame_segments(half_x, half_y), True)}" stroke="#000000"/>',
                circles,
                "  </g>",
                "</svg>",
                "",
            ]
        ),
        encoding="utf-8",
    )


def curve_patch(
    segments: list[tuple[np.ndarray, ...]],
    closed: bool,
    stroke: float,
    color: tuple[float, float, float] | str,
) -> PathPatch:
    vertices = [segments[0][0]]
    codes = [CurvePath.MOVETO]
    for _, control_1, control_2, end in segments:
        vertices.extend((control_1, control_2, end))
        codes.extend((CurvePath.CURVE4, CurvePath.CURVE4, CurvePath.CURVE4))
    if closed:
        vertices.append((0.0, 0.0))
        codes.append(CurvePath.CLOSEPOLY)
    return PathPatch(
        CurvePath(vertices, codes),
        facecolor="none",
        edgecolor=color,
        linewidth=stroke,
        capstyle="round",
        joinstyle="round",
    )


def write_pdf(
    path: Path,
    curves: list[tuple[list[tuple[np.ndarray, ...]], bool, float]],
    half_x: float,
    half_y: float,
    stroke: float,
    particles: np.ndarray,
    mark: float,
    low: float,
    high: float,
) -> None:
    """The same strokes as a PDF, with no text and no embedded font."""
    figure = plt.figure(figsize=(10.0, 5.0))
    axes = figure.add_axes((0.0, 0.0, 1.0, 1.0))
    axes.set_xlim(-half_x, half_x)
    axes.set_ylim(-half_y, half_y)
    axes.set_aspect("equal")
    axes.axis("off")
    for segments, closed, level in curves:
        axes.add_patch(curve_patch(segments, closed, stroke, level_color(level, low, high)))
    axes.add_patch(curve_patch(frame_segments(half_x, half_y), True, stroke, "black"))
    for px, py in particles:
        axes.add_patch(
            Circle(
                (px, py),
                mark,
                facecolor="white",
                edgecolor="#8a1418",
                linewidth=stroke * 1.25,
                zorder=3,
            )
        )
    figure.savefig(path, facecolor="white")
    plt.close(figure)


def choose_configuration(
    n: int,
    beta: float,
    steps: int,
    dt: float,
    seeds: list[int],
) -> tuple[np.ndarray, np.ndarray, int]:
    """Prefer a filled droplet whose particles stay a little apart.

    A large hole reads as an empty lake rather than as petals, and a
    near-collision collapses two rings into one blot.
    """
    radius = disk_radius(n)
    best = None
    for seed in seeds:
        points, energies = sample_langevin(n, beta, steps, dt, seed)
        gap = min_distance(points)
        hole = hole_radius(points, radius)
        print(
            f"seed {seed:3d}  energy {energies[0]:8.2f} -> {energies[-1]:8.2f}  "
            f"min distance {gap:.3f}  hole {hole:.3f}"
        )
        if gap < 0.32:
            continue
        if best is None or hole < best[0] or (hole == best[0] and gap > best[1]):
            best = (hole, gap, points, energies, seed)
    if best is None:
        raise RuntimeError("every seed has a near-collision")
    return best[2], best[3], best[4]


def level_values(
    points: np.ndarray,
    potential: np.ndarray,
    grid_x: np.ndarray,
    grid_y: np.ndarray,
    count: int,
    ring: float,
    outer: int,
) -> np.ndarray:
    """Inner rings, plus extra low levels so the sides of the plate are not blank.

    The top of the window is a high quantile of the level that passes at
    distance `ring` from a particle, not the most isolated one. Past that,
    the rings bunch into dots. Below the valleys, a second run of levels
    follows the potential out to the left and right edges.
    """
    high = float(np.quantile(regular_part(points) - np.log(ring), 0.70))
    # Away from the particles the wings are almost flat, so only a tight
    # run of levels can cross them. The spikes near a stray particle are
    # left out of the measurement.
    nearest = np.min(
        np.hypot(grid_x[..., None] - points[:, 0], grid_y[..., None] - points[:, 1]),
        axis=-1,
    )
    half_x = abs(float(grid_x[0, -1]))
    wings = (np.abs(grid_x) > 0.42 * half_x) & (nearest > 0.55)
    band_low = float(np.quantile(potential[wings], 0.08))
    band_high = float(np.quantile(potential[wings], 0.92))
    if band_high <= band_low:
        band_high = band_low + 0.4
    if high <= band_high:
        raise RuntimeError(f"level window is empty ({band_high:.3f}, {high:.3f})")
    outer_levels = np.linspace(band_low, band_high, outer)
    inner_levels = np.linspace(band_high, high, count)[1:]
    return np.unique(np.concatenate([outer_levels, inner_levels]))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=50)
    parser.add_argument("--beta", type=float, default=2.0)
    parser.add_argument("--steps", type=int, default=60000)
    parser.add_argument("--dt", type=float, default=1e-3)
    parser.add_argument("--spacing", type=float, default=0.009, help="grid step of the potential")
    parser.add_argument("--levels", type=int, default=26)
    parser.add_argument("--outer-levels", type=int, default=18)
    parser.add_argument("--ring", type=float, default=0.11)
    parser.add_argument("--half-factor", type=float, default=1.16)
    parser.add_argument("--knot", type=float, default=0.08, help="arc-length step of the smooth curves")
    parser.add_argument("--stroke", type=float, default=0.42)
    parser.add_argument("--mark", type=float, default=0.055, help="radius of each particle circle")
    parser.add_argument("--seed", type=int, default=8)
    parser.add_argument("--seeds", type=int, nargs="*", default=[1, 2, 3, 4, 5, 6, 7, 8])
    parser.add_argument("--search", action="store_true", help="try --seeds and keep the filled one")
    args = parser.parse_args()

    if args.search:
        points, energies, seed = choose_configuration(
            args.n, args.beta, args.steps, args.dt, list(args.seeds)
        )
    else:
        points, energies = sample_langevin(args.n, args.beta, args.steps, args.dt, args.seed)
        seed = args.seed

    radius = disk_radius(args.n)
    half_y = args.half_factor * radius
    half_x = 2.0 * half_y
    ys = np.linspace(-half_y, half_y, int(round(2.0 * half_y / args.spacing)) + 1)
    xs = np.linspace(-half_x, half_x, int(round(2.0 * half_x / args.spacing)) + 1)
    grid_x, grid_y = np.meshgrid(xs, ys, indexing="xy")
    potential = neutralized_potential(grid_x, grid_y, points)
    levels = level_values(points, potential, grid_x, grid_y, args.levels, args.ring, args.outer_levels)
    curves = contour_curves(xs, ys, potential, levels, args.knot)
    segments = sum(len(pieces) for pieces, _, _ in curves)
    low, high = float(levels[0]), float(levels[-1])

    OUT.mkdir(parents=True, exist_ok=True)
    stem = OUT / f"coulomb{args.n}-levels"
    write_svg(stem.with_suffix(".svg"), curves, half_x, half_y, args.stroke, points, args.mark, low, high)
    write_pdf(stem.with_suffix(".pdf"), curves, half_x, half_y, args.stroke, points, args.mark, low, high)
    np.savez(
        stem.with_suffix(".npz"),
        x=points,
        energy_trace=energies,
        N=args.n,
        beta=args.beta,
        R=radius,
        seed=seed,
        levels=levels,
    )
    print(
        f"kept seed {seed}  min distance {min_distance(points):.3f}  "
        f"levels {levels[0]:.2f} .. {levels[-1]:.2f}  "
        f"{len(curves)} curves, {segments} cubics  "
        f"svg {stem.with_suffix('.svg').stat().st_size}  "
        f"pdf {stem.with_suffix('.pdf').stat().st_size}"
    )


if __name__ == "__main__":
    main()
