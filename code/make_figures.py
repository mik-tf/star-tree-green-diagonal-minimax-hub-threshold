#!/usr/bin/env python3
"""Generate publication figures for unequal-arm k-star Green's diagonal minimax.

Uses pure NumPy and Matplotlib (no scipy) with Okabe-Ito colorblind-safe palette
and clean whitespace layout verified by figure_collision_check.py.
"""
from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path(__file__).resolve().parent.parent / "figures"

# Okabe-Ito colorblind-safe palette
BLUE = "#0072B2"
VERMILION = "#D55E00"
GREEN = "#009E73"
PURPLE = "#CC79A7"
ORANGE = "#E69F00"
DARK = "#222222"


def build_star_laplacian(lengths: tuple[int, ...]) -> np.ndarray:
    k = len(lengths)
    n = 1 + sum(L - 1 for L in lengths)
    A = np.zeros((n, n), dtype=float)
    A[0, 0] = float(k)
    idx = 1
    for L in lengths:
        prev = 0
        for _ in range(1, L):
            cur = idx
            idx += 1
            A[cur, cur] += 2.0
            A[prev, cur] -= 1.0
            A[cur, prev] -= 1.0
            prev = cur
    return A


def project_simplex(v: np.ndarray, M: float) -> np.ndarray:
    if M <= 0.0:
        return np.zeros_like(v)
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - M
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)


def solve_minimax(L_D: np.ndarray, M: float, n_iters: int = 80):
    n = L_D.shape[0]
    if M <= 0.0:
        G = np.linalg.inv(L_D)
        d = np.diag(G)
        return float(np.max(d)), np.zeros(n), d
    w = np.full(n, M / n)
    for outer in range(n_iters):
        G = np.linalg.inv(L_D + np.diag(w))
        diag = np.diag(G)
        S_cur = float(np.max(diag))
        H = G ** 2
        c_vec = diag + H @ w
        beta = min(1e6, 50.0 * (1.25 ** outer))
        L_lip = float(np.max(np.sum(H, axis=1) ** 2)) * beta * 0.25 + 1.0
        v = w.copy()
        y = v.copy()
        t_nes = 1.0
        step = 1.0 / L_lip
        for _ in range(250):
            lin = c_vec - H @ y
            ml = float(np.max(lin))
            ex = np.exp(np.clip(beta * (lin - ml), -60.0, 0.0))
            lam = ex / np.sum(ex)
            grad_v = -(lam @ H)
            v_next = project_simplex(y - step * grad_v, M)
            t_next = 0.5 * (1.0 + np.sqrt(1.0 + 4.0 * t_nes * t_nes))
            if float(np.dot(y - v_next, v_next - v)) > 0.0:
                t_next = 1.0
                y = v_next.copy()
            else:
                y = v_next + ((t_nes - 1.0) / t_next) * (v_next - v)
            v = v_next
            t_nes = t_next
        dw = v - w
        if np.max(np.abs(dw)) < 1e-13 * max(1.0, M):
            break
        alpha = 1.0
        improved = False
        for _ in range(25):
            w_try = w + alpha * dw
            w_try[w_try < 0.0] = 0.0
            if np.sum(w_try) > 0:
                w_try = M * w_try / np.sum(w_try)
            S_try = float(np.max(np.diag(np.linalg.inv(L_D + np.diag(w_try)))))
            if S_try < S_cur - 1e-15:
                w = w_try
                improved = True
                break
            alpha *= 0.5
        if not improved:
            break
    w[w < 1e-12 * M] = 0.0
    if np.sum(w) > 0:
        w = M * w / np.sum(w)
    G = np.linalg.inv(L_D + np.diag(w))
    return float(np.max(np.diag(G))), w, np.diag(G)


def upper_curve_from_r(k: int, h: int, r_vals: np.ndarray):
    M_vals = (1.0 / r_vals + (k - 1) * r_vals - k) + h * (1.0 / r_vals + r_vals - 2.0) + k * (1.0 / r_vals - 2.0)
    S_vals = r_vals / (1.0 - r_vals ** 2)
    w_hub = 1.0 / r_vals + (k - 1) * r_vals - k
    return M_vals, S_vals, w_hub


def make_fig1():
    """Two-panel figure: S_*(M) and w_hub^*(M) across Zero-Hub and Upper Regimes."""
    plt.rcParams.update({
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 9,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.3), constrained_layout=True)

    # Left panel: S_*(M) for S(5,3,2) [k=3, h=4, M0=2] and S(6,4,4,2) [k=4, h=8, M0=44/3]
    # Wait: S(5,3,2) has M0=2, S0=2/3; S(4,3,3) has k=3, h=4, M0=2; let's compare S(5,3,2) and S(7,5,3,2) or S(5,3,2) vs S(3,3,2) [M0=1]
    # Comparing S(5,3,2) (k=3, h=4, M0=2) and S(3,3,2) (k=3, h=2, M0=1) and S(4,2,2,2) (k=4, h=2, M0=20/3)
    # Better: S(5,3,2) (k=3, h=4, M0=2.0) and S(4,3,2,2) (k=4, h=3, M0=8.0) on M in [0, 12]
    stars = [
        ((5, 3, 2), r"$S(5,3,2)$ ($k=3,\ h=4,\ M_0=2$)", BLUE, "-"),
        ((4, 3, 2, 2), r"$S(4,3,2,2)$ ($k=4,\ h=3,\ M_0=8$)", VERMILION, "--"),
    ]
    M_grid = np.linspace(0.0, 12.0, 49)
    for lengths, label, col, ls in stars:
        k = len(lengths)
        h = sum(L - 2 for L in lengths)
        M0 = h * (k - 2) ** 2 / (k - 1) + k * (k - 3)
        S0 = (k - 1) / (k * (k - 2))
        L_D = build_star_laplacian(lengths)
        S_pts = []
        w0_pts = []
        for M in M_grid:
            if M < M0:
                S_v, w_v, _ = solve_minimax(L_D, float(M))
            else:
                lo, hi = 1e-5, 1.0 / (k - 1)
                for _ in range(70):
                    mid = 0.5 * (lo + hi)
                    Mm = (1 / mid + (k - 1) * mid - k) + h * (1 / mid + mid - 2) + k * (1 / mid - 2)
                    if Mm > M:
                        lo = mid
                    else:
                        hi = mid
                r = 0.5 * (lo + hi)
                S_v = r / (1 - r ** 2)
                w_v = np.array([1 / r + (k - 1) * r - k])
            S_pts.append(S_v)
            w0_pts.append(w_v[0])
        ax1.plot(M_grid, S_pts, color=col, linestyle=ls, linewidth=2.1, label=label)
        ax1.plot([M0, M0], [0.15, S0], color=col, linestyle=":", linewidth=1.2, alpha=0.80)
        ax1.plot([M0], [S0], marker="o", markersize=6.5, color=col, markeredgecolor="white", markeredgewidth=0.9, zorder=5)
        ax2.plot(M_grid, w0_pts, color=col, linestyle=ls, linewidth=2.1, label=label)
        ax2.plot([M0], [0.0], marker="o", markersize=6.5, color=col, markeredgecolor="white", markeredgewidth=0.9, zorder=5)

    # Translucent shading for M <= 2 (both zero-hub)
    ax1.axvspan(0.0, 2.0, color=GREEN, alpha=0.10, zorder=1)
    ax1.set_xlim(0.0, 12.0)
    ax1.set_ylim(0.15, 1.65)
    ax1.set_xlabel(r"Total potential budget $M$")
    ax1.set_ylabel(r"Minimax Green diagonal $S_*(M)$")
    ax1.set_title("Minimax diagonal value across regimes")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    # Right panel: w_hub^*(M)
    ax2.plot([2.0, 2.0], [-0.12, 0.35], color=BLUE, linestyle=":", linewidth=1.2, alpha=0.80)
    ax2.plot([8.0, 8.0], [-0.12, 0.35], color=VERMILION, linestyle=":", linewidth=1.2, alpha=0.80)
    ax2.set_xlim(0.0, 12.0)
    ax2.set_ylim(-0.12, 2.25)
    ax2.set_xlabel(r"Total potential budget $M$")
    ax2.set_ylabel(r"Optimal hub potential $w_{\mathrm{hub}}^*(M)$")
    ax2.set_title("Sharp hub-funding threshold at $M_0$")
    ax2.annotate(
        r"$w_{\mathrm{hub}}^* = 0$ on $[0, M_0]$",
        xy=(1.2, 0.0),
        xytext=(0.5, 0.88),
        fontsize=9,
        color=DARK,
        arrowprops=dict(arrowstyle="->", color=DARK, lw=1.0, shrinkA=3, shrinkB=0),
    )
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    out_png = OUT_DIR / "fig1_threshold_and_regimes.png"
    out_pdf = OUT_DIR / "fig1_threshold_and_regimes.pdf"
    fig.savefig(out_png, dpi=220)
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"Wrote {out_png} and {out_pdf}")


def make_fig2():
    """Two-panel figure for S(5,3,2): M=0 diagonal excess vs upper-regime equalization,
    plus rooted-tree multiplier weights b_i > 0."""
    plt.rcParams.update({
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 11,
        "legend.fontsize": 9,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
    })
    lengths = (5, 3, 2)
    k = 3
    L_D = build_star_laplacian(lengths)
    n = L_D.shape[0]
    labels = ["Hub", "A1", "A2", "A3", "A4*", "B1", "B2*", "C1*"]
    x = np.arange(n)

    # M = 0 diagonals
    d_zero = np.diag(np.linalg.inv(L_D))
    # M = M0 = 2 (r = 1/2, d = 2/3)
    d_thresh = np.full(n, 2.0 / 3.0)
    # M = 9 (r = 1/3, d = 3/8)
    d_upper = np.full(n, 3.0 / 8.0)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.3), constrained_layout=True)

    w_bar = 0.27
    ax1.bar(x - w_bar, d_zero, width=w_bar, color=VERMILION, alpha=0.88, label=r"$M=0$ (arm maximum exceeds hub)")
    ax1.bar(x, d_thresh, width=w_bar, color=BLUE, alpha=0.88, label=r"$M=M_0=2$ ($r_0=1/2$, $S_*=2/3$)")
    ax1.bar(x + w_bar, d_upper, width=w_bar, color=GREEN, alpha=0.88, label=r"$M=9$ ($r=1/3$, $S_*=3/8$)")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.8)
    ax1.set_ylim(0.0, 1.80)
    ax1.set_xlabel(r"Interior vertex of $S(5,3,2)$ ($^*$ = tip-adjacent)")
    ax1.set_ylabel(r"Green's diagonal $G_{vv}(w)$")
    ax1.set_title("Diagonal equalization above threshold")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

    # Right panel: dual multipliers b_i vs r/r0 for deg_int in {1, 2, 3, 4}
    r_grid = np.linspace(0.01, 0.50, 200)
    q_grid = (r_grid ** 2) / (1.0 + r_grid ** 2)
    ax2.plot(r_grid, 1.0 - 1.0 * q_grid, color=GREEN, linestyle="-", linewidth=2.0, label=r"Tip-adjacent ($\deg_{\mathrm{int}}=1$)")
    ax2.plot(r_grid, 1.0 - 2.0 * q_grid, color=BLUE, linestyle="--", linewidth=2.0, label=r"Inner arm ($\deg_{\mathrm{int}}=2$)")
    ax2.plot(r_grid, 1.0 - 3.0 * q_grid, color=VERMILION, linestyle="-.", linewidth=2.1, label=r"Hub ($k=3$, $r_0=1/2$)")
    r4_grid = np.linspace(0.01, 1.0 / 3.0, 160)
    q4_grid = (r4_grid ** 2) / (1.0 + r4_grid ** 2)
    ax2.plot(r4_grid, 1.0 - 4.0 * q4_grid, color=PURPLE, linestyle=":", linewidth=2.2, label=r"Hub ($k=4$, $r_0=1/3$)")
    ax2.axhline(0.0, color=DARK, linewidth=1.0, alpha=0.6)
    ax2.plot([0.5, 1.0 / 3.0], [0.4, 0.6], marker="o", markersize=6.0, linestyle="none", color=DARK, zorder=5)
    ax2.set_xlim(0.0, 0.52)
    ax2.set_ylim(0.15, 1.08)
    ax2.set_xlabel(r"Decay parameter $r \in (0, r_0]$")
    ax2.set_ylabel(r"Dual multiplier $b_i = 1 - \deg_{\mathrm{int}}(i)\frac{r^2}{1+r^2}$")
    ax2.set_title("Strict positivity of rooted-tree multipliers")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

    out_png = OUT_DIR / "fig2_exponential_profile.png"
    out_pdf = OUT_DIR / "fig2_exponential_profile.pdf"
    fig.savefig(out_png, dpi=220)
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"Wrote {out_png} and {out_pdf}")


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()


if __name__ == "__main__":
    main()
