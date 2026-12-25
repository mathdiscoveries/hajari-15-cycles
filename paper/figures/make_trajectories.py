#!/usr/bin/env python3
"""Generate Figure 2: 15-step magnitude staircase (k=13) and carry cascade (k=15).

Two side-by-side panels (7.40 in x 2.85 in @ 300 DPI):
  Panel A: log10 |x_n| along the k=13 15-cycle (-33) vs 5 laps of Matthews's listed 3-cycle (-25).
  Panel B: Normalized remainders R/k and integer floor carries (-1,-1,0,0,-1,0,0,-2,-1,0)
           for the 10 divisions of the smallest family member k=15, j=3, c=2, x0=-43.
"""

import argparse
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
TEAL = "#2E86AB"
CORAL = "#A62626"
MUTED = "#4A5568"
RULE = "#C5D4DF"
TINT = "#EDF3F7"


def t_step(x: int, k: int) -> int:
    return (k * k - 1) * x if (x & 1) else x // k


def main(argv=None):
    parser = argparse.ArgumentParser(description="Generate Figure 2 (trajectories & carry cascade).")
    parser.add_argument("-o", "--out", default=None, help="Output PNG path.")
    args = parser.parse_args(argv)

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.2,
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.40, 2.58), dpi=300, facecolor="white",
                                   gridspec_kw={"width_ratios": [1.02, 1.08], "wspace": 0.28,
                                                "left": 0.075, "right": 0.98, "top": 0.86, "bottom": 0.18})

    # ------------------------------------------------------------------
    # Panel A: k = 13 magnitude staircase (-33) vs listed 3-cycle (-25)
    # ------------------------------------------------------------------
    seq13 = [-33]
    for _ in range(15):
        seq13.append(t_step(seq13[-1], 13))
    y13 = [math.log10(abs(x)) for x in seq13]
    steps = list(range(16))

    seq3 = [-25]
    for _ in range(15):
        seq3.append(t_step(seq3[-1], 13))
    y3 = [math.log10(abs(x)) for x in seq3]

    ax1.grid(True, color="#E6EDF2", linewidth=0.55, zorder=0)
    ax1.plot(steps, y3, color="#8AA3B5", linestyle="--", linewidth=1.15, marker="s", markersize=2.8,
             label="Listed 3-cycle ($-25$, 5 laps)", zorder=2)
    ax1.plot(steps, y13, color=NAVY, linewidth=1.45, label="Unlisted 15-cycle ($-33$)", zorder=3)

    for i in range(16):
        is_odd = bool(seq13[i] & 1)
        if i in (0, 15):
            ax1.scatter([i], [y13[i]], color=GOLD, edgecolor=DARK_NAVY, s=34, lw=0.8, zorder=5)
        elif is_odd:
            ax1.scatter([i], [y13[i]], color=NAVY, edgecolor=DARK_NAVY, s=26, lw=0.7, zorder=4)
        else:
            ax1.scatter([i], [y13[i]], color=TINT, edgecolor=NAVY, s=26, lw=0.8, zorder=4)

    # Peak annotation cleanly in open upper-right region, zero overlap with upper-left legend
    ax1.annotate("Peak $x_9 = -154{,}847{,}784$\n(9 digits)", xy=(9, y13[9]), xytext=(12.6, 8.65),
                 fontsize=6.5, fontweight="bold", color=DARK_NAVY, ha="center", va="center",
                 arrowprops=dict(arrowstyle="-|>", color=MUTED, lw=0.7, shrinkA=2, shrinkB=4))
    ax1.annotate("6 consecutive\n$\\lfloor\\cdot/13\\rfloor$ steps", xy=(12.0, y13[12]), xytext=(13.6, 6.35),
                 fontsize=6.3, color=TEAL, fontweight="bold", ha="center", va="center",
                 arrowprops=dict(arrowstyle="-|>", color=TEAL, lw=0.7, shrinkA=2, shrinkB=4))
    ax1.text(0.25, 0.88, "$-33$", fontsize=6.6, fontweight="bold", color=DARK_NAVY)
    ax1.text(14.0, 0.88, "$-33$", fontsize=6.6, fontweight="bold", color=DARK_NAVY)

    ax1.set_xlim(-0.5, 15.8)
    ax1.set_ylim(0.55, 9.65)
    ax1.set_xticks([0, 3, 6, 9, 12, 15])
    ax1.set_yticks([2, 4, 6, 8])
    ax1.set_xlabel("Step $n$ along orbit ($k = 13$)", fontsize=7.8, color=DARK_NAVY)
    ax1.set_ylabel(r"Magnitude $\log_{10}|x_n|$", fontsize=7.8, color=DARK_NAVY)
    ax1.set_title("A. Staircase climb & descent ($k=13$)", fontsize=8.4, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=6)
    ax1.tick_params(labelsize=7.2, colors=MUTED)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#E0E7EC",
               fontsize=6.4, handlelength=1.4, borderpad=0.32)

    # ------------------------------------------------------------------
    # Panel B: Remainder & carry cascade for smallest member k=15, j=3, c=2
    # ------------------------------------------------------------------
    divs = [
        ("x1",  "-c",     -2,  -1),
        ("x3",  "1-j",    -2,  -1),
        ("x5",  "c+1",     3,   0),
        ("x7",  "2j-1",    5,   0),
        ("x9",  "-2c-1",  -5,  -1),
        ("x10", "5j-3",   12,   0),
        ("x11", "5c+2",   12,   0),
        ("x12", "3-9j",  -24,  -2),
        ("x13", "-4c-3", -11,  -1),
        ("x14", "5j-2",   13,   0),
    ]
    k = 15
    xs = np.arange(len(divs))

    ax2.axhspan(-2.0, -1.0, facecolor=AMBER_BG, alpha=0.85, zorder=0)
    ax2.axhspan(-1.0,  0.0, facecolor=TINT, alpha=0.80, zorder=0)
    ax2.axhspan( 0.0,  1.0, facecolor="#FFFFFF", zorder=0)
    for lvl in (-2.0, -1.0, 0.0, 1.0):
        ax2.axhline(lvl, color=RULE, linewidth=0.85, linestyle="--", zorder=1)

    ax2.text(9.85,  0.50, "carry 0",  fontsize=6.3, color=MUTED, fontweight="bold", ha="right", va="center")
    ax2.text(9.85, -0.50, "carry -1", fontsize=6.3, color=NAVY,  fontweight="bold", ha="right", va="center")
    ax2.text(9.85, -1.50, "carry -2", fontsize=6.3, color="#9C710C", fontweight="bold", ha="right", va="center")

    offsets = [
        (-0.24, "top"),     # x1: -c
        (-0.24, "top"),     # x3: 1-j
        (+0.14, "bottom"),  # x5: c+1
        (+0.14, "bottom"),  # x7: 2j-1
        (-0.22, "top"),     # x9: -2c-1
        (+0.28, "bottom"),  # x10: 5j-3 (above dashed line cleanly)
        (+0.28, "bottom"),  # x11: 5c+2 (above dashed line cleanly)
        (-0.18, "top"),     # x12: 3-9j
        (-0.18, "top"),     # x13: -4c-3
        (+0.22, "bottom"),  # x14: 5j-2 (above dashed line cleanly)
    ]
    for i, (step_lbl, sym_lbl, r_val, m_val) in enumerate(divs):
        col = CORAL if m_val == -2 else (NAVY if m_val == -1 else TEAL)
        ax2.vlines(i, 0, r_val / k, color=col, linewidth=1.2, alpha=0.65, zorder=2)
        ax2.scatter([i], [r_val / k], color=col, edgecolor=DARK_NAVY, s=34, lw=0.75, zorder=4)
        dy, va = offsets[i]
        ax2.text(i, r_val / k + dy, f"${sym_lbl}$", fontsize=6.1, color=DARK_NAVY,
                 ha="center", va=va, fontweight="bold", zorder=5)

    ax2.set_xlim(-0.55, 10.05)
    ax2.set_ylim(-2.18, 1.42)
    ax2.set_xticks(xs)
    ax2.set_xticklabels([f"${d[0][0]}_{{{d[0][1:]}}}$" for d in divs])
    ax2.set_yticks([-2, -1, 0, 1])
    ax2.set_xlabel("Even division step ($k=15, j=3, c=2, x_0=-43$)", fontsize=7.8, color=DARK_NAVY)
    ax2.set_ylabel("Normalized remainder $R / k$", fontsize=7.8, color=DARK_NAVY)
    ax2.set_title("B. Ten division remainders & floor carries", fontsize=8.4, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=6)
    ax2.tick_params(labelsize=7.1, colors=MUTED)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    out_path = args.out or os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        "trajectories_13_15.png")
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"Wrote {os.path.basename(out_path)} (7.40in x 2.58in @ 300 DPI; k=13 staircase + k=15 10-carry cascade)")


if __name__ == "__main__":
    main()
