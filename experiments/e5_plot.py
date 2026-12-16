"""Plot the cross-check as a one-column figure.

For the seven adders with carry-in, one colour per adder: the best
closed-form bound proved in Lean (K = 1) divided by the steps of the
reference package (`e5_results.csv`), which implements the cost model (fresh
computed table per gate). At least 1 means the bound holds; growth is slack.
CUDD's steps (`e5_cudd.csv`) are reported in the paper's text only.

Usage: python3 experiments/e5_plot.py [results.csv] [out.pdf]
"""

import csv
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

SERIES = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17", "#6a4ce2"]
MARKERS = ["o", "s", "^", "D", "v", "P", "X"]
TEXT2 = "#666666"


def load(path):
    rows = []
    with open(path) as fh:
        for r in csv.DictReader(fh):
            for key in ("n", "gates", "steps", "weight", "proved"):
                r[key] = int(r[key])
            for key in ("published", "proved_uniform"):
                r[key] = int(r[key]) if r[key] else None
            rows.append(r)
    return rows


def style(ax):
    ax.set_xscale("log", base=2)
    ax.grid(True, which="major", color="#e6e6e6", linewidth=0.6)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color(TEXT2)
    ax.tick_params(colors=TEXT2, labelsize=7)


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "experiments/out/e5_results.csv"
    out = sys.argv[2] if len(sys.argv) > 2 else "experiments/out/e5_figure.pdf"
    rows = load(path)
    plt.rcParams.update({"font.size": 7, "font.family": "serif"})
    fig, ax = plt.subplots(figsize=(3.5, 2.5))

    # Colour follows the adder: the six original slots are kept, Ladner-Fischer
    # takes slot 7.
    adders = ["RCA", "CoSA", "Sklansky", "Kogge-Stone", "Brent-Kung", "Serial",
              "Ladner-Fischer"]
    # Paper naming: the ATS 2021 Ladner-Fischer (Sklansky's network) is LF_0.
    LEGEND = {"Sklansky": r"LF$_0$", "Ladner-Fischer": r"LF$_1$"}
    for i, name in enumerate(adders):
        rs = [r for r in rows if r["adder"] == name]
        ax.plot([r["n"] for r in rs], [r["proved"] / r["steps"] for r in rs],
                color=SERIES[i], marker=MARKERS[i], markersize=3.0, linewidth=1.2,
                label=LEGEND.get(name, name))
    ax.set_yscale("log")
    ax.axhline(1, color=TEXT2, linewidth=0.8, linestyle="--")
    ax.set_ylim(0.5, None)
    ax.set_xlabel("width n")
    ax.set_ylabel("proved bound / steps (package)")
    style(ax)
    handles, labels = ax.get_legend_handles_labels()
    fig.legend(handles, labels, frameon=False, fontsize=6.0, ncol=4, loc="upper center",
               bbox_to_anchor=(0.5, 1.0), columnspacing=1.0, handlelength=1.6)

    fig.tight_layout(rect=(0, 0, 1, 0.86))
    fig.savefig(out)
    fig.savefig(out.replace(".pdf", ".png"), dpi=200)
    print("wrote", out)


if __name__ == "__main__":
    main()
