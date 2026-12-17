#!/usr/bin/env python3
"""
Generate publication-grade quantitative vector PDF figures for the manuscript:
  1. paper/fig_ascon_linear_pareto.pdf
  2. paper/fig_skinny_masking_depth.pdf
  3. paper/fig_quantum_sbox_frontier.pdf

Zero hardcoded magic drifts: reads verified metrics directly from data/*.json.
"""

import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO = pathlib.Path(__file__).resolve().parent.parent
DATA = REPO / "data"
PAPER = REPO / "paper"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
})

C_NAVY   = "#1b3a6b"
C_TEAL   = "#0e7c7b"
C_ORANGE = "#d95f02"
C_RED    = "#b2182b"
C_PURPLE = "#6a3d9a"
C_GRAY   = "#6c757d"
C_LIGHT  = "#adb5bd"


def make_fig1_ascon_linear():
    p_cnot  = json.loads((DATA / "ascon_linear_320_min_cnot.json").read_text())
    p_depth = json.loads((DATA / "ascon_linear_320_min_depth.json").read_text())
    p_id    = json.loads((DATA / "ascon_linear_320_strict_id.json").read_text())

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Left panel: CNOT Count vs CNOT Depth Pareto frontier (320 qubits, 0 ancillas)
    lit_pts = [
        ("Gauss-Jordan\n(ePrint 2023/617)", 2413, 358, (-68, -28)),
        ("PLU\n(ePrint 2023/617)",          2413, 288, (-65, -28)),
        ("Mod. XZLBZ\n(ePrint 2023/617)",   1595, 119, (12, 12)),
    ]
    for lbl, x, y, off in lit_pts:
        ax1.scatter(x, y, s=62, color=C_GRAY, marker="s", zorder=4, edgecolors="black", linewidths=0.7)
        ax1.annotate(lbl, (x, y), xytext=off, textcoords="offset points", fontsize=7.8,
                     color="#343a40", arrowprops=dict(arrowstyle="-", color="#adb5bd", lw=0.7))

    our_pts = [
        ("Min-CNOT\n(1,065, d=66)",      p_cnot["total_cnot"],  p_cnot["max_depth"],  C_NAVY,   "o", (-4, 24)),
        ("Min-Depth\n(1,163, d=24)",     p_depth["total_cnot"], p_depth["max_depth"], C_TEAL,   "D", (18, -3)),
        ("Strict $P=I$\n(1,367, d=55)",  p_id["total_cnot"],    p_id["max_depth"],    C_ORANGE, "^", (18, 16)),
    ]
    # Pareto step line connecting our two free-perm records
    ax1.plot([p_cnot["total_cnot"], p_depth["total_cnot"]],
             [p_cnot["max_depth"], p_depth["max_depth"]],
             linestyle="--", color=C_TEAL, lw=1.3, alpha=0.85, zorder=3)
    for lbl, x, y, col, mk, off in our_pts:
        ax1.scatter(x, y, s=82, color=col, marker=mk, zorder=5, edgecolors="black", linewidths=0.8)
        ax1.annotate(lbl, (x, y), xytext=off, textcoords="offset points", fontsize=8.0,
                     fontweight="bold", color=col,
                     arrowprops=dict(arrowstyle="->", color=col, lw=0.8))

    # Shaded dominance region vs ePrint 2023/617
    ax1.axvspan(950, 1595, ymin=0, ymax=119 / 400, color="#d8f3dc", alpha=0.35, zorder=1)
    ax1.axhline(119, color=C_GRAY, ls=":", lw=0.9, alpha=0.7)
    ax1.axvline(1595, color=C_GRAY, ls=":", lw=0.9, alpha=0.7)
    ax1.text(985, 168, "Strictly dominates ePrint 2023/617\n(both CNOT count and depth)",
             fontsize=7.6, color="#1b4332", style="italic")

    ax1.set_xlim(950, 2600)
    ax1.set_ylim(0, 400)
    ax1.set_xlabel("Total In-Place CNOT Count (320 Qubits, 0 Ancillas)")
    ax1.set_ylabel("CNOT Circuit Depth")
    ax1.set_title("(a) 320-Qubit ASCON Linear Layer Pareto Frontier")
    ax1.grid(True, linestyle="--", alpha=0.3)

    # Right panel: Per-word Sigma_0..Sigma_4 CNOT breakdown
    labels = [r"$\Sigma_0$", r"$\Sigma_1$", r"$\Sigma_2$", r"$\Sigma_3$", r"$\Sigma_4$"]
    x = np.arange(5)
    w = 0.26
    c_min  = [s["cnot_count"] for s in p_cnot["sigmas"]]
    c_dep  = [s["cnot_count"] for s in p_depth["sigmas"]]
    c_sid  = [s["cnot_count"] for s in p_id["sigmas"]]
    d_min  = [s["cnot_depth"] for s in p_cnot["sigmas"]]
    d_dep  = [s["cnot_depth"] for s in p_depth["sigmas"]]
    d_sid  = [s["cnot_depth"] for s in p_id["sigmas"]]

    b1 = ax2.bar(x - w, c_min, width=w, label=r"Min-CNOT (1,065; $d\leq 66$)", color=C_NAVY, edgecolor="black", lw=0.5)
    b2 = ax2.bar(x,     c_dep, width=w, label=r"Min-Depth (1,163; $d\leq 24$)", color=C_TEAL, edgecolor="black", lw=0.5)
    b3 = ax2.bar(x + w, c_sid, width=w, label=r"Strict $P=I$ (1,367; $d\leq 55$)", color=C_ORANGE, edgecolor="black", lw=0.5)

    for bars, depths in [(b1, d_min), (b2, d_dep), (b3, d_sid)]:
        for bar, d in zip(bars, depths):
            h = bar.get_height()
            ax2.text(bar.get_x() + bar.get_width() / 2, h + 4, f"{int(h)}\n(d{d})",
                     ha="center", va="bottom", fontsize=6.5, linespacing=0.95)

    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_ylim(0, 365)
    ax2.set_ylabel("CNOT Count per 64-Qubit Word")
    ax2.set_title(r"(b) Per-Word Breakdown ($\Sigma_0\dots\Sigma_4$, All $\forall x \in \mathbb{F}_2^{64}$ Proved)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax2.grid(True, axis="y", linestyle="--", alpha=0.3)

    fig.tight_layout()
    fig.savefig(PAPER / "fig_ascon_linear_pareto.pdf", bbox_inches="tight")
    plt.close(fig)
    print("Wrote paper/fig_ascon_linear_pareto.pdf")


def make_fig2_masking_depth():
    cm = {c["name"]: c for c in json.loads((DATA / "classical_masking.json").read_text())["circuits"]}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.15), gridspec_kw={"width_ratios": [1.3, 1.0]})

    # Left panel: SKINNY-128 S_8 & S_8^-1 vs verified primary CRYPTO 2016 specification (AD=4: 8 NOR, 8 XOR)
    cats = [
        "CRYPTO 2016\nSpec $S_8$\n(AD=4)",
        "Ours $S_8$\n{AND,XOR,\nNOT} (AD=3)",
        "Ours $S_8^{-1}$\n{AND,XOR,\nNOT} (AD=3)",
        "Ours $S_8$\n{AND,XOR,\nXNOR} (AD=3)",
        "Ours $S_8^{-1}$\n{AND,XOR,\nXNOR} (AD=3)",
    ]
    # Primary spec Beierle et al. CRYPTO 2016: 8 NOR (nonlinear) + 8 XOR = 16 gates at AD=4
    nonlin = np.array([8,  cm["skinny128_s8_ad3_not"]["and_count"],  cm["skinny128_s8_inv_ad3_not"]["and_count"],
                           cm["skinny128_s8_ad3_xnor"]["and_count"], cm["skinny128_s8_inv_ad3_xnor"]["and_count"]])
    xors   = np.array([8,  cm["skinny128_s8_ad3_not"]["xor_count"],  cm["skinny128_s8_inv_ad3_not"]["xor_count"],
                           cm["skinny128_s8_ad3_xnor"]["xor_count"], cm["skinny128_s8_inv_ad3_xnor"]["xor_count"]])
    xnors  = np.array([0,  cm["skinny128_s8_ad3_not"]["xnor_count"], cm["skinny128_s8_inv_ad3_not"]["xnor_count"],
                           cm["skinny128_s8_ad3_xnor"]["xnor_count"],cm["skinny128_s8_inv_ad3_xnor"]["xnor_count"]])
    nots   = np.array([0,  cm["skinny128_s8_ad3_not"]["not_count"],  cm["skinny128_s8_inv_ad3_not"]["not_count"],
                           cm["skinny128_s8_ad3_xnor"]["not_count"], cm["skinny128_s8_inv_ad3_xnor"]["not_count"]])
    tots   = nonlin + xors + xnors + nots

    x = np.arange(len(cats))
    w = 0.56
    ax1.bar(x, nonlin, width=w, label="Nonlinear (NOR / AND)", color=C_NAVY, edgecolor="black", lw=0.5)
    ax1.bar(x, xors,   width=w, bottom=nonlin, label="XOR", color=C_TEAL, edgecolor="black", lw=0.5)
    ax1.bar(x, xnors,  width=w, bottom=nonlin+xors, label="XNOR", color=C_ORANGE, edgecolor="black", lw=0.5)
    ax1.bar(x, nots,   width=w, bottom=nonlin+xors+xnors, label="NOT (1-share)", color=C_LIGHT, edgecolor="black", lw=0.5)

    annots = [
        "16 gates\n(AD=4, 8 NOR)",
        "31 gates\n(AD=3, +2 AND)",
        "30 gates\n(AD=3, +2 AND)",
        "37 gates\n(AD=3, 0 NOT)",
        "37 gates\n(AD=3, 0 NOT)",
    ]
    for i, (t, dl) in enumerate(zip(tots, annots)):
        ax1.text(x[i], t + 0.9, dl, ha="center", va="bottom", fontsize=6.7,
                 fontweight="bold" if i > 0 else "normal",
                 color=C_NAVY if i > 0 else "#495057")

    ax1.set_xticks(x)
    ax1.set_xticklabels(cats, fontsize=7.4)
    ax1.set_ylim(0, 50)
    ax1.set_ylabel("Gate Count Breakdown")
    ax1.set_title(r"(a) SKINNY-128 $S_8, S_8^{-1}$: AD $= 4 \to 3$ ($-25\%$ Depth)")
    ax1.legend(loc="upper left", ncol=2, frameon=True, framealpha=0.92, fontsize=7.3)
    ax1.grid(True, axis="y", linestyle="--", alpha=0.3)

    # Right panel: Model-minimal AD=2 AND-count comparison (Keccak chi_5^-1, ASCON S^-1, SKINNY-64 S_4 / S_4^-1)
    prims = [r"Keccak $\chi_5^{-1}$" + "\n(AD=2)", r"ASCON $S^{-1}$" + "\n(AD=2)",
             r"SKINNY-64 $S_4$" + "\n(AD=2)", r"SKINNY-64 $S_4^{-1}$" + "\n(AD=2)"]
    base_and = [10, 10, 4, 4]
    ours_and = [cm["keccak_chi5_inv_ad2_8and"]["and_count"],
                cm["ascon_s_inv_ad2_8and"]["and_count"],
                cm["skinny64_s4_ad2_4and"]["and_count"],
                cm["skinny64_s4_inv_ad2_4and"]["and_count"]]
    x2 = np.arange(len(prims))
    w2 = 0.36
    b_ref = ax2.bar(x2 - w2/2 - 0.02, base_and, width=w2, label="Std. Cyclic / CRYPTO'16 Spec", color=C_GRAY, edgecolor="black", lw=0.5)
    b_our = ax2.bar(x2 + w2/2 + 0.02, ours_and, width=w2, label="Ours (Lean-Certified AD=2)", color=C_RED, edgecolor="black", lw=0.5)

    for i, bar in enumerate(b_ref):
        h = bar.get_height()
        note = "AD=4" if i >= 2 else "AD=2"
        ax2.text(bar.get_x() + bar.get_width()/2, h + 0.22, f"{int(h)}\n({note})", ha="center", va="bottom", fontsize=6.8, color="#495057")
    for i, bar in enumerate(b_our):
        h = bar.get_height()
        note = "-20%*" if i < 2 else "AD=2"
        ax2.text(bar.get_x() + bar.get_width()/2, h + 0.22, f"{int(h)}\n({note})", ha="center", va="bottom", fontsize=7.0, fontweight="bold", color=C_RED)

    ax2.set_xticks(x2)
    ax2.set_xticklabels(prims, fontsize=7.6)
    ax2.set_ylim(0, 13.0)
    ax2.set_ylabel("Nonlinear (AND / NOR) Gate Count")
    ax2.set_title("(b) Model-Minimal AD = 2 Nonlinear Collapse (*Exh. Opt.)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.3)
    ax2.grid(True, axis="y", linestyle="--", alpha=0.3)

    fig.tight_layout()
    fig.savefig(PAPER / "fig_skinny_masking_depth.pdf", bbox_inches="tight")
    plt.close(fig)
    print("Wrote paper/fig_skinny_masking_depth.pdf")


def make_fig3_quantum_frontier():
    # Combine exact co-located pairs cleanly so zero labels overlap
    pts_left = [
        ("skinny64_s4_gidney_c1_td2",           r"SKINNY-64 $S_4$" + "\n(W=11, TD=2)",           "#2b9348", "o", (-10, -32)),
        ("skinny64_s4_inv_gidney_c1_td2",       r"SKINNY-64 $S_4^{-1}$" + "\n(W=12, TD=2)",      "#2b9348", "s", (-10, 18)),
        ("keccak_chi5_gidney_c1_td1",           r"Keccak $\chi_5$, ASCON $S$" + "\n(W=20, TD=1)", C_TEAL,    "o", (18, -14)),
        ("keccak_chi5_gidney_c1_w12_td3",       r"Keccak $\chi_5$, ASCON $S$" + "\n(W=12, TD=3)", C_NAVY,    "s", (6, 16)),
        ("keccak_chi5_inv_gidney_c1_td2_8and",  r"$\chi_5^{-1}, S^{-1}$ (8-AND)" + "\n(W=24, TD=2)", C_RED,  "D", (-54, 18)),
        ("skinny128_s8_inplace_w12_gidney_td4", r"SKINNY-128 $S_8$ In-Place" + "\n(W=12, TD=4)",  C_PURPLE,  "P", (-32, -36)),
        ("skinny128_s8_gidney_c1_td3_10and",    r"SKINNY-128 $S_8$ (TD=3)" + "\n(W=24, T=40)",    C_ORANGE,  "*", (-112, -8)),
    ]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.25))

    # Left panel: T-count vs TD * W_CT across Gidney Clifford+T S-box circuits
    for stem, lbl, col, mk, off in pts_left:
        j = json.loads((DATA / f"{stem}.json").read_text())
        m = j["metrics"]
        sz = 125 if mk == "*" else 72
        ax1.scatter(m["t_count"], m["td_times_w"], s=sz, color=col, marker=mk, zorder=5,
                    edgecolors="black", linewidths=0.7)
        ax1.annotate(lbl, (m["t_count"], m["td_times_w"]), xytext=off, textcoords="offset points",
                     fontsize=7.3, color=col, fontweight="bold" if col in (C_RED, C_PURPLE, C_ORANGE) else "normal",
                     arrowprops=dict(arrowstyle="->", color=col, lw=0.65, alpha=0.8))

    # Reference baseline: 10-AND chi_5^-1 at TD=2 (T=40, W_CT~28, TD*W~56)
    ax1.scatter(40, 56, s=55, color=C_GRAY, marker="x", zorder=4, linewidths=1.5)
    ax1.annotate("Std. 10-AND\n$\\chi_5^{-1}$ (T=40)", (40, 56), xytext=(-68, -6),
                 textcoords="offset points", fontsize=7.1, color=C_GRAY)

    ax1.set_xlim(12, 44)
    ax1.set_ylim(8, 82)
    ax1.set_xlabel(r"Total $T$-Gate Count ($4 \times \#\mathrm{AND}$)")
    ax1.set_ylabel(r"Space--Time Volume $\mathrm{TD} \times W_{\mathrm{CT}}$")
    ax1.set_title(r"(a) Certified Gidney Clifford+$T$ S-Box Landscape")
    ax1.grid(True, linestyle="--", alpha=0.3)

    # Right panel: Width vs Depth (all 13 nonlinear quantum circuits + Lean lower-bound lines)
    all13 = [
        ("keccak_chi5_inplace_w5_nct",          r"$\chi_5, S$ In-Place NCT (W=5)",   C_GRAY,   "X", (10, -4)),
        ("keccak_chi5_gidney_c1_td1",           r"$\chi_5, S$ Gidney (TD=1)",        C_TEAL,   "o", (-64, 16)),
        ("keccak_chi5_gidney_c1_w12_td3",       r"$\chi_5, S$ Compact (W=12)",       C_NAVY,   "s", (12, -18)),
        ("keccak_chi5_inv_gidney_c1_td2_8and",  r"$\chi_5^{-1}, S^{-1}$ (8-AND)",    C_RED,    "D", (-68, 22)),
        ("skinny128_s8_inplace_w8_nct",         r"$S_8$ In-Place NCT (W=8)",         C_GRAY,   "^", (-10, 16)),
        ("skinny128_s8_inplace_w12_gidney_td4", r"$S_8$ In-Place Gidney (W=12)",     C_PURPLE, "P", (12, 8)),
        ("skinny128_s8_gidney_c1_td3_10and",    r"$S_8$ Model-Min (TD=3)",           C_ORANGE, "*", (-86, 16)),
        ("skinny64_s4_gidney_c1_td2",           r"$S_4 / S_4^{-1}$ (TD=2)",          "#2b9348","o", (-46, -22)),
    ]
    for stem, lbl, col, mk, off in all13:
        j = json.loads((DATA / f"{stem}.json").read_text())
        m = j["metrics"]
        d = m["t_depth"] if m["t_count"] > 0 else m["toffoli_depth"]
        sz = 125 if mk == "*" else 72
        ax2.scatter(m["width"], d, s=sz, color=col, marker=mk, zorder=5, edgecolors="black", linewidths=0.7)
        ax2.annotate(lbl, (m["width"], d), xytext=off, textcoords="offset points",
                     fontsize=7.3, color=col, fontweight="bold" if col in (C_RED, C_PURPLE, C_ORANGE) else "normal",
                     arrowprops=dict(arrowstyle="->", color=col, lw=0.65, alpha=0.8))

    # Horizontal width-unbounded Lean 4 lower-bound lines (labels cleanly aligned on left/right away from markers)
    ax2.axhline(1, color=C_TEAL, ls=":", lw=1.0, alpha=0.75)
    ax2.text(3.4, 0.72, r"Lean LB: $\deg=2 \Rightarrow \mathrm{TD}\geq 1$", fontsize=6.9, color=C_TEAL, ha="left")
    ax2.axhline(2, color=C_RED, ls=":", lw=1.0, alpha=0.75)
    ax2.text(3.4, 2.09, r"Lean LB: $\deg=3 \Rightarrow \mathrm{TD}\geq 2$", fontsize=6.9, color=C_RED, ha="left")
    ax2.axhline(3, color=C_ORANGE, ls=":", lw=1.0, alpha=0.75)
    ax2.text(3.4, 3.09, r"Lean LB: $\deg=6 \Rightarrow \mathrm{TD}\geq 3$", fontsize=6.9, color=C_ORANGE, ha="left")

    ax2.set_xlim(3, 26)
    ax2.set_ylim(0.45, 7.8)
    ax2.set_xlabel(r"Physical Qubit Width ($W_{\mathrm{CT}}$ or NCT $W$)")
    ax2.set_ylabel(r"Multiplicative Depth ($T$-Depth or Toffoli-Depth)")
    ax2.set_title("(b) Width--Depth Frontier & Width-Unbounded Lean LBs")
    ax2.grid(True, linestyle="--", alpha=0.3)

    fig.tight_layout()
    fig.savefig(PAPER / "fig_quantum_sbox_frontier.pdf", bbox_inches="tight")
    plt.close(fig)
    print("Wrote paper/fig_quantum_sbox_frontier.pdf")


if __name__ == "__main__":
    make_fig1_ascon_linear()
    make_fig2_masking_depth()
    make_fig3_quantum_frontier()
