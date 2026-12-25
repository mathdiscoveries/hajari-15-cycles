#!/usr/bin/env python3
"""Generate Figure 3: Parameter rectangle at k = 101 and cycle-count growth through k = 1,001.

Two side-by-side panels (7.40 in x 2.85 in @ 300 DPI):
  Panel A: Exact (j, c) parameter grid at k = 101 showing the 36 valid family cells
           (j in {13,15,17,19}, c in {2,4,...,18}) inside the decoupled inequalities.
  Panel B: Log-log growth of Matthews's listed (k^2-1)/4, swept extra cycles E(k) for
           odd 13 <= k <= 101 (explicitly marked with sweep boundary k = 101), exact
           family count F(k) for odd 15 <= k <= 1,001, and asymptotic k^2/225.
"""

import argparse
import os
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import numpy as np

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
TEAL = "#2E86AB"
CORAL = "#A62626"
MUTED = "#4A5568"
RULE = "#C5D4DF"
EMPTY = "#F6F8FA"


def load_sweep_ek(sweeps_tsv: Path) -> list[tuple[int, int]]:
    rows: list[tuple[int, int]] = []
    for line in sweeps_tsv.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#") or s.startswith("k\t"):
            continue
        parts = s.split("\t")
        k_val, ek_val = int(parts[0]), int(parts[5])
        if ek_val > 0:
            rows.append((k_val, ek_val))
    return rows


def family_count(k: int) -> int:
    if k < 15 or k % 2 == 0:
        return 0
    m_lo = (k - 5 + 17) // 18
    m_hi = (k - 5) // 10
    return max(0, m_hi - m_lo + 1) * ((k - 3) // 10)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Generate Figure 3 (k=101 parameter grid & growth curves).")
    parser.add_argument("-o", "--out", default=None, help="Output PNG path.")
    parser.add_argument("-d", "--data", default=None, help="Path to portable sweeps-k3-101.tsv.")
    args = parser.parse_args(argv)

    data_path = Path(args.data) if args.data else Path(__file__).resolve().parent.parent / "data" / "sweeps-k3-101.tsv"
    sweep_ek = load_sweep_ek(data_path)

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.2,
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.40, 2.58), dpi=300, facecolor="white",
                                   gridspec_kw={"width_ratios": [0.95, 1.15], "wspace": 0.28,
                                                "left": 0.075, "right": 0.98, "top": 0.86, "bottom": 0.18})

    # ------------------------------------------------------------------
    # Panel A: (j, c) parameter rectangle at k = 101 (36 cells)
    # ------------------------------------------------------------------
    k0 = 101
    js = list(range(3, 25, 2))
    cs = list(range(2, 24, 2))
    j_lo, j_hi = (k0 + 4) / 9.0, k0 / 5.0
    c_hi = (k0 - 3) / 5.0

    for j in js:
        for c in cs:
            valid = (j_lo <= j <= j_hi) and (2 <= c <= c_hi)
            fc = NAVY if valid else EMPTY
            ec = DARK_NAVY if valid else "#DDE5EC"
            lw = 0.7 if valid else 0.5
            ax1.add_patch(Rectangle((j - 0.85, c - 0.85), 1.70, 1.70,
                                    facecolor=fc, edgecolor=ec, linewidth=lw, zorder=2))

    ax1.axvline(j_lo, color=CORAL, linestyle="--", linewidth=1.05, zorder=4)
    ax1.axvline(j_hi, color=CORAL, linestyle="--", linewidth=1.05, zorder=4)
    ax1.axhline(c_hi, color=GOLD, linestyle="--", linewidth=1.15, zorder=4)

    ax1.text(j_lo - 0.35, 21.8, "$(k+4)/9$", fontsize=6.4, color=CORAL, fontweight="bold", ha="right", va="bottom")
    ax1.text(j_hi + 0.35, 21.8, "$k/5$", fontsize=6.4, color=CORAL, fontweight="bold", ha="left", va="bottom")
    ax1.text(2.4, c_hi + 0.55, "$c = (k-3)/5$", fontsize=6.4, color="#9C710C", fontweight="bold", ha="left", va="bottom")

    # Clean callout in open left area pointing into the 4x9 valid rectangle (zero gridline collision)
    ax1.annotate("36 valid\n15-cycles\n(4 × 9)", xy=(12.2, 10.0), xytext=(6.6, 10.0),
                 fontsize=6.7, color=DARK_NAVY, fontweight="bold", ha="center", va="center",
                 bbox=dict(boxstyle="round,pad=0.30", facecolor="white", edgecolor=NAVY, lw=0.75),
                 arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.9, shrinkA=2, shrinkB=2), zorder=5)

    ax1.set_xlim(1.8, 24.4)
    ax1.set_ylim(0.8, 24.2)
    ax1.set_xticks([3, 7, 11, 15, 19, 23])
    ax1.set_yticks([2, 6, 10, 14, 18, 22])
    ax1.set_xlabel("Odd parameter $j$", fontsize=7.8, color=DARK_NAVY)
    ax1.set_ylabel("Even parameter $c$", fontsize=7.8, color=DARK_NAVY)
    ax1.set_title("A. Decoupled $(j,c)$ rectangle at $k=101$", fontsize=8.4, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=6)
    ax1.tick_params(labelsize=7.2, colors=MUTED)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # ------------------------------------------------------------------
    # Panel B: Log-log growth curves (listed, swept E(k) <= 101, family F(k) <= 1001)
    # ------------------------------------------------------------------
    ax2.grid(True, which="major", color="#E6EDF2", linewidth=0.55, zorder=0)

    ks_all = np.arange(3, 1003, 2)
    listed = (ks_all.astype(float) ** 2 - 1.0) / 4.0
    ks_fam = np.arange(15, 1003, 2)
    fks = np.array([family_count(int(k)) for k in ks_fam], dtype=float)
    asym = (ks_fam.astype(float) ** 2) / 225.0

    ek_x = np.array([p[0] for p in sweep_ek], dtype=float)
    ek_y = np.array([p[1] for p in sweep_ek], dtype=float)

    ax2.plot(ks_all, listed, color="#8AA3B5", linewidth=1.2, linestyle="-",
             label="Matthews listed $(k^2-1)/4$", zorder=2)
    ax2.plot(ks_fam, asym, color=TEAL, linewidth=1.2, linestyle="--",
             label=r"Family asymptotic $k^2/225$", zorder=2)
    ax2.plot(ks_fam, fks, color=NAVY, linewidth=1.35,
             label="Proved family $F(k)$ ($k \\leq 1{,}001$)", zorder=3)
    ax2.scatter(ek_x, ek_y, color=GOLD, edgecolor=DARK_NAVY, s=16, lw=0.55,
                label=r"Swept $E_{\geq 2}(k)$ ($k \leq 101$)", zorder=4)
    ax2.scatter([13], [1], color=CORAL, edgecolor=DARK_NAVY, marker="*", s=62, lw=0.6,
                label="$k=13$ witness ($-33$)", zorder=5)

    ax2.axvline(101, color=MUTED, linestyle=":", linewidth=0.95, zorder=2)
    ax2.text(112, 1.25, "Sweep limit\n$k = 101$", fontsize=6.4, color=MUTED, ha="left", va="bottom")

    # Place annotations cleanly in open white corridors with zero curve crossings
    ax2.annotate(r"$E_{\geq 2}(101)=100$", xy=(101, 100), xytext=(125, 1300),
                 fontsize=6.5, fontweight="bold", color="#9C710C", ha="left", va="center",
                 arrowprops=dict(arrowstyle="-|>", color=GOLD, lw=0.75, shrinkA=2, shrinkB=3))
    ax2.annotate("$F(1{,}001)=4{,}356$", xy=(1001, 4356), xytext=(480, 120),
                 fontsize=6.5, fontweight="bold", color=DARK_NAVY, ha="center", va="center",
                 arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.75, shrinkA=2, shrinkB=3))

    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(2.6, 1380)
    ax2.set_ylim(0.65, 4.5e5)
    ax2.set_xticks([3, 13, 101, 1001])
    ax2.set_xticklabels(["3", "13", "101", "1001"])
    ax2.set_yticks([1, 10, 100, 1000, 10000, 100000])
    ax2.set_xlabel("Odd modulus $k$", fontsize=7.8, color=DARK_NAVY)
    ax2.set_ylabel("Number of negative cycles", fontsize=7.8, color=DARK_NAVY)
    ax2.set_title("B. Cycle counts vs. modulus $k$ (log-log)", fontsize=8.4, fontweight="bold",
                  color=DARK_NAVY, loc="left", pad=6)
    ax2.tick_params(labelsize=7.1, colors=MUTED)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#E0E7EC",
               fontsize=6.1, handlelength=1.4, borderpad=0.3, labelspacing=0.22)

    out_path = args.out or os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        "growth_and_region.png")
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"Wrote {os.path.basename(out_path)} (7.40in x 2.58in @ 300 DPI; k=101 36-cell rectangle + log-log growth)")


if __name__ == "__main__":
    main()
