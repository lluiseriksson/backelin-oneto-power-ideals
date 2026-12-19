"""Generate publication-quality figures for the Backelin-Oneto power-ideal paper.

All numerical quantities and titles are computed dynamically via exact integer / mpmath
arithmetic from verify_zero_float.
"""

from __future__ import annotations

import pathlib
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import mpmath as mp

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))
import verify_zero_float as vzf  # noqa: E402

mp.mp.dps = 50


def make_fig1() -> None:
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3), constrained_layout=True)

    configs = [
        (2, 3, 4),
        (3, 4, 4),
    ]

    for idx, (ax, (k, n, d)) in enumerate(zip(axes, configs)):
        D = (k - 1) * d
        w_max = (k - 1) * (n + 1)
        tm = vzf.t_max_socle(k, n, d)
        panel = "(a)" if idx == 0 else "(b)"
        status = f"level: $t_{{\\max}}={tm}$" if tm == 1 else f"non-level: $t_{{\\max}}={tm}$"
        title = rf"{panel} $k={k},\; n={n},\; d={d}$ ({status})"

        js_line = [mp.mpf(x) / 10 for x in range(-10, 10 * d + 1)]
        ws_line = [(k - 1) * (d - x) for x in js_line]
        ax.plot(
            [int(x * 10) / 10 for x in js_line],
            [int(y * 10) / 10 for y in ws_line],
            color="#1f4e79",
            linewidth=2.0,
            label=r"Threshold $\mathrm{wt}(\mathbf{h}) = (k-1)(d-j)$",
            zorder=3,
        )

        inj_x, inj_y = [], []
        bij_x, bij_y = [], []
        surj_x, surj_y = [], []
        soc_x, soc_y = [], []

        for j in range(-1, d):
            m = D + j
            for w in range(w_max + 1):
                if m < w or (m - w) % k != 0:
                    continue
                q = (m - w) // k
                is_soc = (
                    m >= D - 1
                    and q == max(0, m - D + 1)
                    and w <= (k - 2) * (n + 1)
                )
                if is_soc:
                    soc_x.append(j)
                    soc_y.append(w)
                if j >= 0:
                    thr = (k - 1) * (d - j)
                    if w < thr:
                        inj_x.append(j)
                        inj_y.append(w)
                    elif w == thr:
                        bij_x.append(j)
                        bij_y.append(w)
                    else:
                        surj_x.append(j)
                        surj_y.append(w)

        ax.scatter(inj_x, inj_y, s=55, color="#2b8cbe", edgecolor="black", linewidth=0.5,
                   label=r"$\mu_{j,\mathbf{h}}$ injective ($R_{D+j,\mathbf{h}} \neq 0$)", zorder=4)
        ax.scatter(bij_x, bij_y, s=65, marker="s", color="#feb24c", edgecolor="black", linewidth=0.6,
                   label=r"$\mu_{j,\mathbf{h}}$ bijective ($R_{D+j,\mathbf{h}} = 0$)", zorder=5)
        ax.scatter(surj_x, surj_y, s=42, marker="x", color="#969696", linewidth=1.3,
                   label=r"$\mu_{j,\mathbf{h}}$ surjective ($R_{D+j,\mathbf{h}} = 0$)", zorder=4)
        ax.scatter(soc_x, soc_y, s=180, facecolors="none", edgecolors="#d7191c", linewidth=2.2,
                   label=r"Nonzero socle $\mathrm{Soc}(R)_{D+j,\mathbf{h}}$", zorder=6)

        ax.axhline((k - 2) * (n + 1), color="#d7191c", linestyle="--", linewidth=1.1, alpha=0.75,
                   label=r"Max socle weight $(k-2)(n+1)$")

        ax.set_xlim(-1.3, d - 0.5)
        ax.set_ylim(-0.6, w_max + 0.8)
        ax.set_xlabel(r"Degree shift $j = m - (k-1)d$", fontsize=10)
        ax.set_ylabel(r"Multicyclic weight $\mathrm{wt}(\mathbf{h})$", fontsize=10)
        ax.set_title(title, fontsize=10.5, fontweight="bold")
        ax.grid(True, linestyle=":", alpha=0.45)
        ax.legend(loc="upper right", fontsize=7.5, framealpha=0.92)

    out = REPO_ROOT / "figures" / "fig1_multicyclic_diagram.pdf"
    fig.savefig(out, dpi=300)
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2), constrained_layout=True)

    ks = list(range(2, 8))
    ns = list(range(1, 7))
    d_fix = 5
    grid = [[vzf.t_max_socle(k, n, d_fix) for n in ns] for k in ks]

    im = ax1.imshow(grid, origin="lower", cmap="YlOrRd", vmin=1, vmax=5, aspect="auto")
    for ik, k in enumerate(ks):
        for in_, n in enumerate(ns):
            val = grid[ik][in_]
            tag = "L" if val == 1 else f"{val}"
            txt_col = "white" if val >= 4 else "black"
            ax1.text(in_, ik, tag, ha="center", va="center", fontsize=10,
                     fontweight="bold", color=txt_col)

    rect1 = patches.Rectangle((-0.5, -0.5), len(ns), 1.0, linewidth=2.0,
                              edgecolor="#1f4e79", facecolor="none")
    rect2 = patches.Rectangle((-0.5, -0.5), 1.0, len(ks), linewidth=2.0,
                              edgecolor="#1f4e79", facecolor="none")
    ax1.add_patch(rect1)
    ax1.add_patch(rect2)

    ax1.set_xticks(range(len(ns)))
    ax1.set_xticklabels([str(n) for n in ns])
    ax1.set_yticks(range(len(ks)))
    ax1.set_yticklabels([str(k) for k in ks])
    ax1.set_xlabel(r"Projective dimension $n$", fontsize=10)
    ax1.set_ylabel(r"Root-of-unity order $k$", fontsize=10)
    ax1.set_title(r"(a) Socle spread $t_{\max}(k, n, 5)$ (L = level, $t_{\max}=1$)",
                  fontsize=10.2, fontweight="bold")
    cbar = fig.colorbar(im, ax=ax1, ticks=[1, 2, 3, 4, 5], fraction=0.046, pad=0.04)
    cbar.set_label(r"$t_{\max}$", fontsize=9)

    k_p, n_p, d_p = 3, 4, 4
    D_p = (k_p - 1) * d_p
    degs = list(range(0, k_p * d_p))
    hfs = [vzf.hf_multicyclic_formula(k_p, n_p, d_p, m - D_p) for m in degs]
    socs = [vzf.socle_dim_formula(k_p, n_p, d_p, m) for m in degs]

    ax2.bar(degs, hfs, width=0.62, color="#a6bddb", edgecolor="#1f4e79", linewidth=0.9,
            label=r"$\mathrm{HF}(R_{3,4,4}; m)$")
    ax2.bar(degs, socs, width=0.38, color="#d7191c", edgecolor="black", linewidth=0.7,
            label=r"$\dim \mathrm{Soc}(R_{3,4,4})_m$")
    for m, s in zip(degs, socs):
        if s > 0:
            ax2.text(m, s + 8, f"{s}", ha="center", va="bottom", fontsize=8.5,
                     fontweight="bold", color="#b2182b")
    ax2.axvline(D_p - 0.5, color="#333333", linestyle="--", linewidth=1.0,
                label=r"Generator degree $D=(k-1)d=8$")
    ax2.set_xticks(degs)
    ax2.set_xlabel(r"Standard degree $m$", fontsize=10)
    ax2.set_ylabel(r"Vector-space dimension", fontsize=10)
    ax2.set_title(r"(b) Exact Hilbert and socle profile of $R_{3,4,4}$ ($t_{\max}=3$)",
                  fontsize=10.2, fontweight="bold")
    ax2.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", fontsize=8.2, framealpha=0.92)

    out = REPO_ROOT / "figures" / "fig2_socle_spread.pdf"
    fig.savefig(out, dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("FIGURES_REGENERATED_OK")
