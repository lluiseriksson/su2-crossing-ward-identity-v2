#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-3B7MWNSJS18TYAA4 v2."""
from __future__ import annotations

import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), gridspec_kw={"width_ratios": [1.05, 1.15]})

    # Panel A: Exact iterated Ward coefficients c_dir(k) = (-1/4)^k and c_rev(k) = (1/2)((-1/4)^k - (3/4)^k)
    ks = np.arange(0, 9)
    c_dir = (-0.25) ** ks
    c_rev = 0.5 * ((-0.25) ** ks - (0.75) ** ks)
    c_rev_rev = (0.75) ** ks

    ax1.axhline(0.0, color="#666666", lw=0.8, ls="--")
    ax1.plot(ks, c_dir, "o-", color="#1b4f72", lw=1.8, ms=5.5, label=r"$c_{\mathrm{dir}}(k) = (-1/4)^k$ (triplet decay)")
    ax1.plot(ks, c_rev, "s-", color="#b03a2e", lw=1.8, ms=5.5, label=r"$c_{\mathrm{rev}}(k) = \frac{1}{2}((-1/4)^k-(3/4)^k)$")
    ax1.plot(ks, c_rev_rev, "^--", color="#1e8449", lw=1.5, ms=5.0, label=r"Singlet eigenvalue $(3/4)^k$ on $W_{\mathrm{rev}}$")
    ax1.annotate(r"$(-1/4,\,-1/2)$" + "\n(Ward Thm 5.1)", xy=(1, -0.5), xytext=(2.0, -0.62),
                 arrowprops=dict(arrowstyle="->", color="#b03a2e", lw=1.0), fontsize=8.0, color="#7b241c")
    ax1.set_title("(a) Iterated Crossing Ward Weights $\\mathcal{M}_{12}^k W_{\\mathrm{dir}}$")
    ax1.set_xlabel("Iteration order $k$")
    ax1.set_ylabel("Exact rational weight")
    ax1.set_xticks(ks)
    ax1.set_ylim(-0.72, 1.12)
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel B: Verification & Claim Boundary Pipeline
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 10)
    ax2.axis("off")
    ax2.set_title("(b) Exact Machine-Checked Ward Chain & Open Boundary")

    boxes = [
        (0.4, 7.6, 4.1, 1.9, "#fdebd0", "#b9770e",
         "OPEN: Extended Gauge Invariance\nfrom Planar Crossing Geometry\n(General multi-crossing loops)"),
        (5.3, 7.6, 4.3, 1.9, "#fadbd8", "#922b21",
         "OPEN (General): Weak 4-Face Identity\n$A_t \\mathbb{E}[W] = -2\\,\\mathbb{E}[(\\Sigma_a D_{1,a}D_{2,a}\\rho)W]$\n(Verified on nested fig-8, $\\kappa=2$)"),
        (0.4, 4.4, 4.1, 2.2, "#d4efdf", "#1e8449",
         "VERIFIED (Analytic + Lean/SymPy):\nPauli Flows $\\gamma_a(t)$ & Two-Step\nHaar IBP Transfer ($a\\in\\{1,2,3\\}$)\n$[D_{1,a},D_{2,b}]=0$"),
        (5.3, 4.4, 4.3, 2.2, "#d6eaf8", "#1f618d",
         "VERIFIED (Lean 4.36.0 + SymPy):\nRank-2 Fierz + Cayley-Hamilton\nSkein Closure & 2D Singlet-Triplet\nEigenbasis ($\\lambda = -1/4,\\, +3/4$)"),
        (1.6, 0.8, 6.8, 2.4, "#e8daef", "#6c3483",
         "HEADLINE COMPILED WARD THEOREM (Thm 5.1 & Cor 5.2):\n"
         "$\\int (\\Sigma_a D_{1,a}D_{2,a}\\rho)\\,W_{\\mathrm{dir}}\\,d\\mu_H^E = -\\frac{1}{4}\\mathbb{E}[W_{\\mathrm{dir}}] - \\frac{1}{2}\\mathbb{E}[W_{\\mathrm{rev}}]$\n"
         "All-orders $\\mathcal{M}_{12}^k$ hierarchy; exact nested fig-8 benchmark ($\\kappa=2$)"),
    ]
    for x, y, w, h, fc, ec, txt in boxes:
        patch = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.18", facecolor=fc, edgecolor=ec, lw=1.4)
        ax2.add_patch(patch)
        ax2.text(x + w / 2, y + h / 2, txt, ha="center", va="center", fontsize=7.6, color="#1c2833")

    # Arrows
    ax2.annotate("", xy=(5.25, 8.55), xytext=(4.55, 8.55), arrowprops=dict(arrowstyle="->", lw=1.3, color="#922b21", ls="--"))
    ax2.annotate("", xy=(7.45, 6.7), xytext=(7.45, 7.52), arrowprops=dict(arrowstyle="->", lw=1.3, color="#922b21", ls="--"))
    ax2.annotate("", xy=(5.25, 5.5), xytext=(4.55, 5.5), arrowprops=dict(arrowstyle="->", lw=1.4, color="#1f618d"))
    ax2.annotate("", xy=(3.6, 3.3), xytext=(2.45, 4.35), arrowprops=dict(arrowstyle="->", lw=1.4, color="#1e8449"))
    ax2.annotate("", xy=(6.4, 3.3), xytext=(7.45, 4.35), arrowprops=dict(arrowstyle="->", lw=1.4, color="#1f618d"))

    fig.tight_layout(pad=1.1)
    fig.savefig(FIG_DIR / "fig1_crossing_ward_architecture.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.0))

    # Panel A: Exact nested figure-eight expectations and Makeenko-Migdal area derivative
    t1 = np.linspace(0.0, 2.2, 400)
    t2_vals = [0.2, 0.8]
    colors = ["#1b4f72", "#2874a6"]
    for t2, col in zip(t2_vals, colors):
        e_dir = 0.5 * (3.0 * np.exp(-2.0 * t1) - 1.0) * np.exp(-0.75 * t2)
        a_op = 0.75 * (np.exp(-2.0 * t1) + 1.0) * np.exp(-0.75 * t2)
        ls = "-" if t2 == 0.2 else "--"
        ax1.plot(t1, e_dir, color=col, ls=ls, lw=1.8, label=rf"$\mathbb{{E}}[W_{{\mathrm{{dir}}}}]$ ($t_2={t2}$)")
        ax1.plot(t1, a_op, color="#b03a2e" if t2 == 0.2 else "#d35400", ls=ls, lw=1.6,
                 label=rf"$(2\partial_{{t_2}}-\partial_{{t_1}})\mathbb{{E}}[W_{{\mathrm{{dir}}}}]$ ($t_2={t2}$)")

    t1_star = 0.5 * np.log(3.0)
    ax1.axhline(0.0, color="#666666", lw=0.8, ls=":")
    ax1.axvline(t1_star, color="#1e8449", lw=1.1, ls="-.")
    ax1.annotate(r"Zero crossing" + "\n" + r"$t_1^* = \frac{1}{2}\ln 3 \approx 0.549$",
                 xy=(t1_star, 0.0), xytext=(t1_star + 0.22, -0.34),
                 arrowprops=dict(arrowstyle="->", color="#1e8449", lw=1.0), fontsize=8.0, color="#196f3d")
    ax1.set_title(r"(a) Nested Figure-Eight Benchmark ($\kappa = 2$ Exact)")
    ax1.set_xlabel(r"Inner face area $t_1$")
    ax1.set_ylabel("Expectation / area derivative")
    ax1.set_ylim(-0.52, 1.45)
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper right", fontsize=7.6, frameon=True, framealpha=0.92)

    # Panel B: Strict non-pointwise obstruction residual at (I_2, I_2)
    t1_pos = np.linspace(0.25, 2.5, 400)
    t2_fix = 0.5

    def residual_id(t1_arr: np.ndarray, t2_val: float, M_max: int) -> np.ndarray:
        k2 = sum(((n + 1) ** 2) * np.exp(-0.25 * n * (n + 2) * t2_val) for n in range(M_max + 1))
        neg_d1_k1 = sum(((n + 1) ** 2) * (0.25 * n * (n + 2)) * np.exp(-0.25 * n * (n + 2) * t1_arr)
                        for n in range(1, M_max + 1))
        return k2 * neg_d1_k1

    for M_max, col, ls in [(1, "#7f8c8d", ":"), (2, "#2e86c1", "--"), (3, "#d35400", "-."), (12, "#8e44ad", "-")]:
        lbl = f"Full heat kernel ($M={M_max}$)" if M_max == 12 else f"Truncation $M={M_max}$"
        ax2.semilogy(t1_pos, residual_id(t1_pos, t2_fix, M_max), color=col, ls=ls, lw=1.7, label=lbl)

    ax2.set_title(r"(b) Strict Pointwise Obstruction at $(I_2, I_2)$ ($t_2 = 0.5$)")
    ax2.set_xlabel(r"Inner face area $t_1$")
    ax2.set_ylabel(r"Residual $-\partial_{t_1}\rho_{t_1,t_2}(I_2,I_2) > 0$")
    ax2.grid(True, which="both", alpha=0.25, ls=":")
    ax2.legend(loc="upper right", fontsize=7.8, frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.1)
    fig.savefig(FIG_DIR / "fig2_nested_figure8_benchmark.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> int:
    make_fig1()
    make_fig2()
    print(f"Generated figures in {FIG_DIR}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
