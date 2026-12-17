#!/usr/bin/env python3
"""
Plot the sharp planar Gaussian minorant f, its Fourier transform f_hat,
and the heat kernel p_t at the self-dual time t = 1 / (4 pi) (alpha = 1),
computed from the exact 20x20 linear system (Appendix C).

Three-panel layout (2-over-1):
  - Top-left:  Linear view of p_t, f, f_hat near the first shell s = 1.
  - Top-right: Raw f and p_t on a symmetric-log y-axis on [0, 7.5],
               showing tangencies at s = 1, 3, 4, 7 and negative dips of f.
  - Bottom:    Undamped e^{pi h s} (p_t, f, f_hat) on [0, 46.5] to cancel
               exponential decay and display every shell of A_2 and the extra
               modulo-36 superset nodes 40, 45 (with dedicated legend & zoom).

Outputs vector PDF (survey), SVG (slides), and PNG (preview).
"""

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.font_manager as fm
from matplotlib.gridspec import GridSpec
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "illustrations" / "out"
SLIDES_DIR = ROOT / "slides" / "openai"
FONTS_DIR = ROOT / "slides" / "fonts"


def setup_fonts():
    for name in (
        "lmroman10-regular.otf",
        "lmroman10-italic.otf",
        "lmroman10-bold.otf",
        "lmroman10-bolditalic.otf",
    ):
        p = FONTS_DIR / name
        if p.exists():
            fm.fontManager.addfont(str(p))
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["Latin Modern Roman", "STIXGeneral", "DejaVu Serif"],
        "mathtext.fontset": "cm",
        "axes.unicode_minus": True,
        "svg.fonttype": "path",
        "pdf.fonttype": 42,
    })


def build_minorant_model():
    I_set = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
    f_nodes = [1, 3, 4, 7, 9, 12, 13, 16, 19, 21]
    L_nodes = [0] + f_nodes

    b = np.sqrt(3.0) / 2.0
    B = 4.0 / 3.0
    h = 17.0 / 50.0
    H = 27.0 / 50.0
    eta = H - h
    kappa = np.pi / 36.0
    t_freq = np.arange(16) / 18.0
    b_fold = np.array([1.0 if j == 0 else 2.0 for j in range(16)])

    poly = np.array([1.0 + 0j])
    for a in I_set:
        ang = np.pi * a / 18.0
        fac = np.array([-np.exp(1j * ang), 2.0 + 0j, -np.exp(-1j * ang)])
        poly = np.convolve(poly, fac)
    P_coeff = poly[15:]

    Q_map, D_map = {}, {}
    for n in I_set:
        pj = P_coeff * np.exp(1j * np.pi * t_freq * n)
        pt = np.pi * t_freq
        Q_map[n] = np.sum(-pj.real * pt**2)
        D_map[n] = np.sum(pj.imag * pt**3) / (3.0 * Q_map[n])

    V_col = P_coeff * b_fold
    M_cols = np.zeros((16, 22), dtype=complex)
    for idx, n in enumerate(L_nodes):
        for j in range(16):
            ells = np.arange(j + 1, 16)
            if len(ells) > 0:
                terms = P_coeff[ells] * np.exp(1j * np.pi * (t_freq[ells] - t_freq[j]) * n)
                sc = np.sum(terms * (ells - j))
                sd = np.sum(terms)
            else:
                sc, sd = 0j, 0j
            M_cols[j, 2 * idx] = -4.0 * kappa**2 * b_fold[j] * sc
            M_cols[j, 2 * idx + 1] = 1j * kappa * b_fold[j] * (P_coeff[j] + 2.0 * sd)

    def wave_data(k, v, t):
        denom = k**2 + t**2
        Xk = B / denom
        lam = (k + 1j * t) / (b * denom)
        zeta = -t * Xk + 1j * (k * Xk - v)
        return Xk, lam, zeta

    def R_op_col(n, k, v, col_S):
        _, lam, zeta = wave_data(k, v, t_freq)
        i_pi_zeta = 1j * np.pi * zeta
        base = lam * np.exp(i_pi_zeta * n) * col_S
        return -np.sum(base.real) / Q_map[n], np.sum(((D_map[n] - i_pi_zeta) * base).real) / Q_map[n]

    R0 = np.zeros((20, 3))
    R = np.zeros((20, 20))
    for r_idx, n in enumerate(f_nodes):
        for c_idx, (col_S, k_val) in enumerate([(M_cols[:, 0], H), (M_cols[:, 1], H), (V_col, h)]):
            R0[2 * r_idx : 2 * r_idx + 2, c_idx] = R_op_col(n, k_val, H, col_S)
        for c_idx in range(20):
            R[2 * r_idx : 2 * r_idx + 2, c_idx] = R_op_col(n, H, H, M_cols[:, 2 + c_idx])

    inv_ImR = np.linalg.inv(np.eye(20) - R)
    inv_IpR = np.linalg.inv(np.eye(20) + R)

    Yf = np.zeros((20, 8))
    for pos, n in enumerate([1, 3, 4, 7]):
        fac = (Q_map[1] / Q_map[n]) * np.exp(np.pi * eta * n)
        Yf[2 * pos, 2 * pos] = fac
        Yf[2 * pos + 1, 2 * pos] = fac * (np.pi * eta - D_map[n])
        Yf[2 * pos + 1, 2 * pos + 1] = -fac

    gamma1 = np.zeros((3, 8))
    gamma2 = np.zeros((3, 8))
    gamma1[0, 1] = gamma2[0, 1] = 11.0 / 25.0
    gamma1[2, 1] = -3.0 / 500.0
    gamma2[2, 1] = 3.0 / 500.0

    U_plus = inv_ImR @ (Yf + R0 @ (gamma2 + gamma1))
    U_minus = inv_IpR @ (Yf + R0 @ (gamma2 - gamma1))
    A1 = np.vstack([gamma1[:2], 0.5 * (U_plus + U_minus), gamma1[2:]])
    A2 = np.vstack([gamma2[:2], 0.5 * (U_plus - U_minus), gamma2[2:]])

    XH, lamH, _ = wave_data(H, H, t_freq)
    Xh, lamh, _ = wave_data(h, h, t_freq)

    def evaluate(alpha, s, rescaled=False):
        s = np.asarray(s, dtype=float)
        z = 1.0 / (np.pi * (alpha / b - h))
        w, u, p = np.exp(-2.0 / z), np.exp(-3.0 / z), np.exp(-6.0 / z)
        e = np.array([z, 1.0, z * w, w, z * u, u, z * p, p])
        u1, u2 = A1 @ e, A2 @ e

        S1_H, S2_H = M_cols @ u1[:22], M_cols @ u2[:22]
        S1_h, S2_h = V_col * u1[22], V_col * u2[22]

        if rescaled:
            exp_H = np.exp(-np.pi * (eta - 1j * t_freq)[:, None] * s[None, :])
            exp_h = np.exp(1j * np.pi * t_freq[:, None] * s[None, :])
            exp_H_hat = lamH[:, None] * np.exp(-np.pi * ((XH * H - h) + 1j * XH * t_freq)[:, None] * s[None, :])
            exp_h_hat = lamh[:, None] * np.exp(-np.pi * ((Xh * h - h) + 1j * Xh * t_freq)[:, None] * s[None, :])
            k_val = np.exp(-s / z)
        else:
            exp_H = np.exp(-np.pi * (H - 1j * t_freq)[:, None] * s[None, :])
            exp_h = np.exp(-np.pi * (h - 1j * t_freq)[:, None] * s[None, :])
            exp_H_hat = lamH[:, None] * np.exp(-np.pi * (XH * (H + 1j * t_freq))[:, None] * s[None, :])
            exp_h_hat = lamh[:, None] * np.exp(-np.pi * (Xh * (h + 1j * t_freq))[:, None] * s[None, :])
            k_val = np.exp(-np.pi * (alpha / b) * s)

        F1 = np.real(S1_H @ exp_H + S1_h @ exp_h + S2_H @ exp_H_hat + S2_h @ exp_h_hat)
        F2 = np.real(S2_H @ exp_H + S2_h @ exp_h + S1_H @ exp_H_hat + S1_h @ exp_h_hat)
        norm = Q_map[1] * z * np.exp(1.0 / z)
        return alpha * k_val, alpha * F1 / norm, alpha * F2 / norm

    return evaluate, I_set, h


def make_figure():
    setup_fonts()
    evaluate, I_set, h = build_minorant_model()
    alpha = 1.0  # t = 1 / (4 pi)

    s_max = 46.5
    a2_shells = sorted({
        m * m + m * n + n * n
        for m in range(-12, 13)
        for n in range(-12, 13)
        if 0 < m * m + m * n + n * n <= s_max
    })
    N_nodes = sorted({k for k in range(1, int(s_max) + 1) if (k % 36) in set(I_set)})
    extra_nodes = sorted(set(N_nodes) - set(a2_shells))

    # Palette harmonized with slides & survey
    c_ink = "#4e1010"      # deep burgundy: f(s) and A_2 shells
    c_heat = "#8b5a5a"     # muted rose-taupe: heat kernel p_t(s)
    c_fhat = "#0d6e6e"     # rich deep teal: Fourier transform f_hat(s)
    c_extra = "#d06b00"    # warm amber-ochre: superset nodes N \ A_2
    c_axis = "#c8b6b6"
    c_soft = "#6e4646"

    fig = plt.figure(figsize=(11.0, 6.55), facecolor="white")
    gs = GridSpec(2, 2, height_ratios=[0.95, 1.18], hspace=0.40, wspace=0.22, figure=fig)
    ax1 = fig.add_subplot(gs[0, 0])
    ax_mid = fig.add_subplot(gs[0, 1])
    ax2 = fig.add_subplot(gs[1, :])

    for ax in (ax1, ax_mid, ax2):
        ax.set_facecolor("white")
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
        ax.spines["left"].set_color(c_axis)
        ax.spines["bottom"].set_color(c_axis)
        ax.spines["left"].set_linewidth(0.9)
        ax.spines["bottom"].set_linewidth(0.9)
        ax.tick_params(colors=c_ink, labelsize=9.6, width=0.8, length=4)

    # ==================== TOP-LEFT: Linear view of p_t, f, f_hat ====================
    s1_max = 1.65
    s1 = np.linspace(0.0, s1_max, 1200)
    p1, f1, fh1 = evaluate(alpha, s1, rescaled=False)

    ax1.fill_between(s1, f1, p1, color=c_heat, alpha=0.10, linewidth=0)
    ax1.fill_between(s1, 0.0, fh1, color=c_fhat, alpha=0.08, linewidth=0)
    ax1.axhline(0.0, color=c_axis, lw=0.85, zorder=1)
    ax1.axvline(1.0, color=c_ink, ls=":", lw=1.05, alpha=0.55, zorder=2)

    ax1.plot(s1, p1, ls=(0, (5.5, 3.0)), color=c_heat, lw=1.8, zorder=3,
             label=r"Heat kernel $p_t$")
    ax1.plot(s1, f1, color=c_ink, lw=2.2, zorder=4,
             label=r"Minorant $f \leq p_t$")
    ax1.plot(s1, fh1, color=c_fhat, lw=2.0, zorder=4,
             label=r"Fourier transform $\widehat{f} \geq 0$")

    _, f_at1, fh_at1 = evaluate(alpha, np.array([1.0]), rescaled=False)
    ax1.scatter([1.0], [f_at1[0]], color=c_ink, edgecolor="white", linewidth=0.85, s=44, zorder=6)
    ax1.scatter([1.0], [fh_at1[0]], color=c_fhat, edgecolor="white", linewidth=0.85, s=44, zorder=6)

    ax1.annotate(
        r"$f(1)=p_t(1)$",
        xy=(1.0, f_at1[0] + 0.015), xytext=(1.06, 0.30),
        fontsize=9.0, color=c_ink,
        arrowprops=dict(arrowstyle="-|>", color=c_ink, lw=0.8, alpha=0.75,
                        connectionstyle="arc3,rad=0.18"),
    )
    ax1.annotate(
        r"$\widehat{f}(1)=0$",
        xy=(1.015, 0.005), xytext=(1.15, 0.12),
        fontsize=9.0, color=c_fhat,
        arrowprops=dict(arrowstyle="-|>", color=c_fhat, lw=0.8, alpha=0.75,
                        connectionstyle="arc3,rad=-0.16"),
    )

    ax1.set_xlim(0.0, s1_max)
    ax1.set_ylim(-0.055, 1.07)
    ax1.set_xticks([0, 0.5, 1.0, 1.5])
    ax1.set_xticklabels(["0", "0.5", "1", "1.5"])
    ax1.set_yticks([0, 0.25, 0.5, 0.75, 1.0])
    ax1.set_ylabel("Value", color=c_ink, fontsize=10.0)
    ax1.set_xlabel(r"$s = b\,|x|^2$  (and $b\,|\xi|^2$ for $\widehat{f}$)", color=c_ink, fontsize=9.8, labelpad=2)
    ax1.set_title(
        r"Linear scale ($t = \frac{1}{4\pi}$, $\alpha = 1$): $p_t$, $f$, and $\widehat{f}$",
        color=c_ink, fontsize=10.5, loc="left", pad=7,
    )
    ax1.legend(
        loc="upper right",
        frameon=True, facecolor="white", edgecolor="#ead8d8", framealpha=0.95,
        fontsize=8.8, handlelength=2.0, borderpad=0.45,
    )

    # ==================== TOP-RIGHT: Raw f and p_t on symlog y-scale ====================
    sm_max = 7.6
    sm = np.linspace(0.0, sm_max, 2500)
    pm, fm, _ = evaluate(alpha, sm, rescaled=False)

    ax_mid.axhline(0.0, color=c_axis, lw=0.85, zorder=1)
    ax_mid.fill_between(sm, fm, pm, color=c_heat, alpha=0.10, linewidth=0)
    ax_mid.fill_between(sm, fm, 0.0, where=(fm < 0), color=c_ink, alpha=0.07, linewidth=0)

    mid_shells = [1, 3, 4, 7]
    for n in mid_shells:
        ax_mid.axvline(n, color=c_ink, ls=":", lw=0.95, alpha=0.45, zorder=2)

    ax_mid.plot(sm, pm, ls=(0, (5.5, 3.0)), color=c_heat, lw=1.8, zorder=3,
                label=r"Heat kernel $p_t(s)$")
    ax_mid.plot(sm, fm, color=c_ink, lw=2.1, zorder=4,
                label=r"Minorant $f(s)$")

    _, fm_nodes, _ = evaluate(alpha, np.array(mid_shells, dtype=float), rescaled=False)
    ax_mid.scatter(mid_shells, fm_nodes, color=c_ink, edgecolor="white", linewidth=0.8, s=40, zorder=6)

    ax_mid.set_yscale("symlog", linthresh=5e-6, linscale=0.55)
    ax_mid.set_xlim(0.0, sm_max)
    ax_mid.set_ylim(-2e-3, 1.8)
    ax_mid.set_yticks([1e0, 1e-2, 1e-4, 0, -1e-4])
    ax_mid.set_xticks([0, 1, 3, 4, 7])
    ax_mid.set_xlabel(r"$s = b\,|x|^2$", color=c_ink, fontsize=9.8, labelpad=2)
    ax_mid.set_ylabel("Value (symlog)", color=c_ink, fontsize=10.0)
    ax_mid.set_title(
        r"Raw $f$ and $p_t$ (symlog scale): contacts at $s = 1, 3, 4, 7$",
        color=c_ink, fontsize=10.5, loc="left", pad=7,
    )
    ax_mid.legend(
        loc="upper right",
        frameon=True, facecolor="white", edgecolor="#ead8d8", framealpha=0.95,
        fontsize=8.8, handlelength=2.0, borderpad=0.45,
    )

    # ==================== BOTTOM: Undamped e^{\pi h s} view with full legend ====================
    s2 = np.linspace(0.0, s_max, 5000)
    p2, f2, fh2 = evaluate(alpha, s2, rescaled=True)

    ax2.fill_between(s2, f2, 0.0, where=(f2 <= 0), color=c_ink, alpha=0.07, linewidth=0)
    ax2.fill_between(s2, 0.0, fh2, where=(fh2 >= 0), color=c_fhat, alpha=0.08, linewidth=0)
    ax2.axhline(0.0, color=c_axis, lw=0.85, zorder=1)

    for n in a2_shells:
        ax2.axvline(n, color=c_ink, ls=":", lw=0.8, alpha=0.30, zorder=1)
    for n in extra_nodes:
        ax2.axvline(n, color=c_extra, ls=":", lw=1.35, alpha=0.82, zorder=2)

    ax2.plot(s2, p2, ls=(0, (5.5, 3.0)), color=c_heat, lw=1.55, zorder=3)
    ax2.plot(s2, f2, color=c_ink, lw=1.85, zorder=4)
    ax2.plot(s2, fh2, color=c_fhat, lw=1.75, zorder=4)

    _, f2_a2, _ = evaluate(alpha, np.array(a2_shells, dtype=float), rescaled=True)
    ax2.scatter(a2_shells, f2_a2, color=c_ink, edgecolor="white", linewidth=0.55, s=26, zorder=6)
    ax2.scatter([1.0], [0.0], color=c_fhat, edgecolor="white", linewidth=0.55, s=26, zorder=6)

    _, f2_ex, _ = evaluate(alpha, np.array(extra_nodes, dtype=float), rescaled=True)
    ax2.scatter(extra_nodes, f2_ex, color=c_extra, edgecolor="white", linewidth=0.7, s=46, zorder=7)

    ax2.set_xlim(0.0, s_max)
    ax2.set_ylim(-0.42, 0.56)
    ax2.set_yticks([-0.4, -0.2, 0.0, 0.2, 0.4])
    xticks_val = [0, 4, 9, 13, 16, 21, 25, 31, 36, 40, 45]
    ax2.set_xticks(xticks_val)
    for tick_lbl, val in zip(ax2.get_xticklabels(), xticks_val):
        if val in extra_nodes:
            tick_lbl.set_color(c_extra)
            tick_lbl.set_fontweight("bold")
    ax2.set_ylabel(r"Multiplied by $e^{\pi h s}$", color=c_ink, fontsize=10.0)
    ax2.set_xlabel(r"$s = b\,|x|^2$  (and $b\,|\xi|^2$ for $\widehat{f}$)", color=c_ink, fontsize=9.8, labelpad=3)
    ax2.set_title(
        r"Undamped by $e^{\pi h s}$ ($h = \frac{17}{50}$) to cancel $e^{-\pi h s}$ decay: double tangencies on the entire modulo-$36$ grid $\mathcal{N}$",
        color=c_ink, fontsize=10.5, loc="left", pad=7,
    )

    # Clear, dedicated legend for the bottom plot in the upper-right empty space (s > 36)
    bottom_handles = [
        Line2D([0], [0], color=c_heat, lw=1.6, ls=(0, (5.5, 3.0)), label=r"$e^{\pi h s}\,p_t(s)$ (heat kernel)"),
        Line2D([0], [0], color=c_ink, lw=1.9, label=r"$e^{\pi h s}\,f(s)$ (minorant $\leq e^{\pi h s}p_t$)"),
        Line2D([0], [0], color=c_fhat, lw=1.8, label=r"$e^{\pi h s}\,\widehat{f}(s)$ (Fourier transform $\geq 0$)"),
        Line2D([0], [0], color=c_ink, ls=":", lw=1.0, marker="o", ms=4.8, mfc=c_ink, mec="white", mew=0.6,
               label=r"$A_2$ shells $m^2\!+\!mn\!+\!n^2$"),
        Line2D([0], [0], color=c_extra, ls=":", lw=1.25, marker="o", ms=5.3, mfc=c_extra, mec="white", mew=0.6,
               label=r"Extra nodes $\mathcal{N}\backslash A_2$ ($40, 45$)"),
    ]
    ax2.legend(
        handles=bottom_handles,
        loc="upper right",
        frameon=True,
        facecolor="white",
        edgecolor="#ead8d8",
        framealpha=0.96,
        fontsize=8.3,
        handlelength=1.9,
        borderpad=0.45,
        labelspacing=0.35,
    )

    # Zoomed inset on [38.2, 46.2] placed cleanly above y = 0
    axins = ax2.inset_axes([0.075, 0.56, 0.29, 0.39])
    axins.set_facecolor("#fffdfd")
    for sp in axins.spines.values():
        sp.set_color("#d9c2c2")
        sp.set_linewidth(0.85)
    s_in = np.linspace(38.2, 46.2, 1200)
    _, f_in, fh_in = evaluate(alpha, s_in, rescaled=True)
    axins.axhline(0.0, color=c_axis, lw=0.75)
    axins.fill_between(s_in, f_in, 0.0, where=(f_in <= 0), color=c_ink, alpha=0.08, linewidth=0)
    axins.fill_between(s_in, 0.0, fh_in, where=(fh_in >= 0), color=c_fhat, alpha=0.09, linewidth=0)
    for n in [39, 43]:
        axins.axvline(n, color=c_ink, ls=":", lw=0.85, alpha=0.45)
        axins.scatter([n], [0.0], color=c_ink, edgecolor="white", lw=0.5, s=24, zorder=6)
    for n in [40, 45]:
        axins.axvline(n, color=c_extra, ls=":", lw=1.25, alpha=0.85)
        axins.scatter([n], [0.0], color=c_extra, edgecolor="white", lw=0.6, s=34, zorder=7)
    axins.plot(s_in, f_in, color=c_ink, lw=1.55, zorder=4)
    axins.plot(s_in, fh_in, color=c_fhat, lw=1.45, zorder=4)
    axins.set_xlim(38.2, 46.2)
    axins.set_ylim(-0.0155, 0.0155)
    axins.set_xticks([39, 40, 43, 45])
    for tick_lbl, val in zip(axins.get_xticklabels(), [39, 40, 43, 45]):
        if val in extra_nodes:
            tick_lbl.set_color(c_extra)
            tick_lbl.set_fontweight("bold")
    axins.set_yticks([-0.01, 0, 0.01])
    axins.tick_params(labelsize=7.8, colors=c_ink, length=2.5, pad=2)
    axins.set_title(
        r"Zoom near $s \in [39, 45]$ (extra nodes $40, 45$)",
        fontsize=8.2, color=c_soft, pad=3,
        bbox=dict(facecolor="white", edgecolor="none", pad=1.2),
    )

    fig.subplots_adjust(left=0.075, right=0.985, top=0.94, bottom=0.085)

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    SLIDES_DIR.mkdir(parents=True, exist_ok=True)

    pdf_path = OUT_DIR / "minorant_f.pdf"
    svg_path = SLIDES_DIR / "minorant_f.svg"
    png_path = OUT_DIR / "minorant_f.png"

    fig.savefig(pdf_path, bbox_inches="tight", pad_inches=0.06)
    fig.savefig(svg_path, bbox_inches="tight", pad_inches=0.06)
    fig.savefig(png_path, dpi=220, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Wrote:\n  {pdf_path}\n  {svg_path}\n  {png_path}")


if __name__ == "__main__":
    make_figure()
