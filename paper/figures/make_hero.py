#!/usr/bin/env python3
"""Generate Page-1 wide-banner Hero Graphic for `hajari-15-cycles` (Draft 1).

Designed at 1:1 print scale (6.50 in x 1.60 in at 300 DPI, aspect ratio 4.06:1)
for placement at width=0.96\\linewidth inside hughes-article.cls.
Crisp print typography with zero overlapping text.
"""

import argparse
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch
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


def family_count(k: int) -> int:
    if k < 15 or k % 2 == 0:
        return 0
    m_lo = (k - 5 + 17) // 18
    m_hi = (k - 5) // 10
    return max(0, m_hi - m_lo + 1) * ((k - 3) // 10)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Generate Page-1 hero figure for hajari-15-cycles.")
    parser.add_argument("-o", "--out", default=None, help="Output PNG path.")
    args = parser.parse_args(argv)

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.0,
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    fig = plt.figure(figsize=(6.50, 1.60), dpi=300, facecolor="white")
    gs = fig.add_gridspec(1, 3, width_ratios=[1.02, 1.04, 1.06], wspace=0.30,
                          left=0.025, right=0.985, top=0.81, bottom=0.22)

    # ------------------------------------------------------------------
    # Panel A: 15-step ring loop through -33 at k = 13
    # ------------------------------------------------------------------
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_facecolor("white")
    ax1.set_aspect("equal")
    ax1.set_xlim(-1.72, 1.72)
    ax1.set_ylim(-1.38, 1.40)
    ax1.axis("off")

    seq = [-33]
    for _ in range(15):
        seq.append(t_step(seq[-1], 13))
    seq = seq[:-1]

    R = 0.94
    angles = [math.pi / 2 - 2 * math.pi * i / 15 for i in range(15)]
    coords = [(R * math.cos(a), R * math.sin(a)) for a in angles]

    for i in range(15):
        x0, y0 = coords[i]
        x1, y1 = coords[(i + 1) % 15]
        is_odd = bool(seq[i] & 1)
        col = NAVY if is_odd else TEAL
        arr = FancyArrowPatch(
            (x0, y0), (x1, y1),
            arrowstyle="-|>,head_length=2.7,head_width=1.5",
            color=col, linewidth=0.9, shrinkA=5.0, shrinkB=5.0, zorder=2
        )
        ax1.add_patch(arr)

    for i, (cx, cy) in enumerate(coords):
        is_odd = bool(seq[i] & 1)
        if i == 0:
            fc, ec, lw = GOLD, DARK_NAVY, 1.0
        elif i == 9:
            fc, ec, lw = AMBER_BG, CORAL, 1.0
        elif is_odd:
            fc, ec, lw = NAVY, DARK_NAVY, 0.7
        else:
            fc, ec, lw = TINT, TEAL, 0.75
        ax1.add_patch(Circle((cx, cy), 0.105, facecolor=fc, edgecolor=ec, linewidth=lw, zorder=3))

    key_labels = {
        0: ("-33", (0.0, 1.18), "center", "bottom", DARK_NAVY, "bold"),
        1: ("-5,544", (0.68, 1.04), "left", "center", MUTED, "normal"),
        3: ("-71.7k", (1.12, 0.34), "left", "center", MUTED, "normal"),
        7: ("-12.0M", (0.30, -1.19), "left", "top", MUTED, "normal"),
        9: ("-154.8M", (-0.68, -1.06), "right", "top", CORAL, "bold"),
        12: ("-70.5k", (-1.12, 0.30), "right", "center", MUTED, "normal"),
        14: ("-418", (-0.58, 1.04), "right", "center", MUTED, "normal"),
    }
    for _idx, (txt, (lx, ly), ha, va, col, fw) in key_labels.items():
        ax1.text(lx, ly, txt, fontsize=6.1, fontweight=fw, color=col, ha=ha, va=va, zorder=4)

    # Compact center legend well clear of all ring circles
    ax1.text(0.0, 0.17, "5 × 168", fontsize=5.8, color=NAVY, fontweight="bold", ha="center", va="center")
    ax1.text(0.0, -0.17, "10 ÷ 13", fontsize=5.8, color=TEAL, fontweight="bold", ha="center", va="center")
    ax1.set_title("15-cycle at $k=13$ ($x_0=-33$)", fontsize=7.6, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=4)

    # ------------------------------------------------------------------
    # Panel B: Overlapping k-windows [5j, 9j-4] covering every odd k >= 15
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.set_facecolor("white")
    ax2.grid(True, axis="x", color="#E6EDF2", linewidth=0.55, zorder=0)

    js = [3, 5, 7, 9, 11]
    for row, j in enumerate(js):
        lo, hi = 5 * j, 9 * j - 4
        ax2.barh(row, hi - lo, left=lo, height=0.54, facecolor=NAVY, edgecolor=DARK_NAVY,
                 linewidth=0.65, alpha=0.88, zorder=3)
        if j <= 7:
            ax2.text(hi + 2.0, row, f"[{lo},{hi}]", fontsize=6.0, color=DARK_NAVY,
                     va="center", ha="left", zorder=4)
        else:
            ax2.text(lo - 2.0, row, f"[{lo},{hi}]", fontsize=6.0, color=DARK_NAVY,
                     va="center", ha="right", zorder=4)

    ax2.axvline(13, color=CORAL, linestyle="--", linewidth=1.05, zorder=4)
    ax2.text(10.8, 3.8, "$k=13$", fontsize=6.3, fontweight="bold", color=CORAL,
             ha="right", va="center", rotation=90)

    ax2.set_yticks(range(len(js)))
    ax2.set_yticklabels([f"$j={j}$" for j in js])
    ax2.set_xlim(0, 102)
    ax2.set_ylim(-0.6, len(js) - 0.35)
    ax2.set_xticks([15, 35, 55, 75, 95])
    ax2.set_xlabel("Odd modulus $k$", fontsize=7.2, color=DARK_NAVY, labelpad=2)
    ax2.set_title("Windows $[5j, 9j-4]$ cover $k\\geq 15$", fontsize=7.6, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=4)
    ax2.tick_params(labelsize=6.6, colors=MUTED, length=2.0, pad=1.5)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # ------------------------------------------------------------------
    # Panel C: Quadratic growth F(k) vs k^2/225 through k = 1001
    # ------------------------------------------------------------------
    ax3 = fig.add_subplot(gs[0, 2])
    ax3.set_facecolor("white")
    ax3.grid(True, which="major", color="#E6EDF2", linewidth=0.55, zorder=0)

    ks = np.arange(15, 1003, 2)
    fks = np.array([family_count(int(k)) for k in ks], dtype=float)
    asym = (ks.astype(float) ** 2) / 225.0

    ax3.plot(ks, asym, color=TEAL, linestyle="--", linewidth=1.15, label=r"$k^2/225$", zorder=2)
    ax3.plot(ks, fks, color=NAVY, linewidth=1.25, label=r"Family $F(k)$", zorder=3)

    pts = [(15, 1, "1", (27, 0.72), "left"),
           (101, 36, "36", (165, 13.0), "left"),
           (1001, 4356, "4,356", (580, 4400), "right")]
    for kx, ky, lbl, (tx, ty), ha in pts:
        ax3.scatter([kx], [ky], color=GOLD, edgecolor=DARK_NAVY, s=18, lw=0.65, zorder=5)
        ax3.annotate(lbl, xy=(kx, ky), xytext=(tx, ty),
                     fontsize=6.4, fontweight="bold", color=DARK_NAVY, ha=ha, va="center",
                     arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.45, shrinkA=1, shrinkB=2))

    ax3.set_xscale("log")
    ax3.set_yscale("log")
    ax3.set_xlim(12, 1350)
    ax3.set_ylim(0.42, 9500)
    ax3.set_xticks([15, 100, 1000])
    ax3.set_xticklabels(["15", "100", "1000"])
    ax3.set_yticks([1, 100, 1000])
    ax3.set_xlabel("Odd modulus $k$", fontsize=7.2, color=DARK_NAVY, labelpad=2)
    ax3.set_ylabel("Family 15-cycles", fontsize=7.2, color=DARK_NAVY, labelpad=1.5)
    ax3.set_title("Quadratic family growth $F(k)$", fontsize=7.6, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=4)
    ax3.tick_params(labelsize=6.6, colors=MUTED, length=2.0, pad=1.5)
    ax3.spines["top"].set_visible(False)
    ax3.spines["right"].set_visible(False)
    ax3.legend(loc="upper left", frameon=False, fontsize=6.4, handlelength=1.2,
               borderpad=0.1, labelspacing=0.18)

    out_path = args.out or os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        "hero_hajari_15_cycles.png")
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"Wrote {os.path.basename(out_path)} (6.50in x 1.60in @ 300 DPI; k=13 ring, j-windows, F(k) to k=1001)")


if __name__ == "__main__":
    main()
