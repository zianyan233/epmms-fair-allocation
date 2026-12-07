"""Regenerate the manuscript figure. Requires Matplotlib 3.10 or later."""
from math import sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt


def draw_curve(ax, start, factor, **style):
    xs = [start + (1 - start) * i / 300 for i in range(301)]
    ax.plot(xs, [factor(x) for x in xs], **style)


def main():
    baseline = (2 * sqrt(19) - 4) / 5
    blue = "#205a79"
    grey = "#4a4a4a"
    plt.rcParams.update({
        "font.family": "DejaVu Serif",
        "font.size": 9,
        "mathtext.fontset": "dejavuserif",
        "pdf.fonttype": 42,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })
    fig, ax = plt.subplots(figsize=(6.0, 2.5))
    fig.subplots_adjust(left=0.12, right=0.98, bottom=0.24, top=0.95)
    draw_curve(ax, 14/15, lambda x: 4/(2 + 3*x), color=blue, linewidth=1.8,
               label=r"This paper  $4/(2+3\beta)$")
    draw_curve(ax, baseline, lambda x: 4/(4 + x), color=grey, linestyle="--",
               linewidth=1.5, label=r"Feldman–Nissan  $4/(4+\beta)$")
    previous = 4/(4 + baseline)
    ax.plot([baseline, 19/20, 19/20], [previous, previous, 80/97],
            color="#828282", linewidth=0.8, linestyle=":")
    ax.scatter([14/15, 19/20, 1], [5/6, 80/97, 4/5], color=blue, s=17, zorder=3)
    ax.scatter([baseline], [previous], color=grey, marker="s", s=22, zorder=3)
    for x, y, label in [(14/15, 5/6, r"$5/6$"), (19/20, 80/97, r"$80/97$")]:
        ax.annotate(label, (x, y), xytext=(6, 2), textcoords="offset points",
                    color=blue, ha="left", va="bottom")
    ax.set_xlim(0.931, 1.0015)
    ax.set_ylim(0.7985, 0.837)
    ax.set_xticks([14/15, baseline, 19/20, 0.975, 1],
                  [r"$14/15$", r"$\beta_*$", r"$19/20$", r"$0.975$", r"$1$"])
    ax.set_yticks([0.80, 0.81, 0.82, 0.83])
    ax.set_xlabel(r"EFX factor $\beta$")
    ax.set_ylabel("PMMS factor")
    ax.legend(loc="upper right", frameon=False, fontsize=8.5)
    ax.tick_params(length=3)
    output = Path(__file__).resolve().parents[1] / "paper" / "figures" / "tradeoff.pdf"
    fig.savefig(output, metadata={"CreationDate": None, "ModDate": None,
                                 "Title": "Achievable PMMS and EFX factors"})
    plt.close(fig)


if __name__ == "__main__":
    main()
