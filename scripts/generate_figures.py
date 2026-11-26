"""
Generate 3 publication-grade 300-DPI figures for Paper 101:
  fig1_remond_minimax_collapse.png       — Theorem 1: Global constant collapse 2 -> 1.13 & exact minimax (ln 5)^(1/4)
  fig2_centered_diagonal_a1_error.png    — Theorem 2: Stirling-centered falling-factorial sandwich & A_1(x) bias removal
  fig3_lind_singmaster_binary_law.png    — Theorem 3: Exact golden-ratio collapse & {0,1} Lind-Singmaster counting law
"""
from __future__ import annotations

import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path(__file__).resolve().parent.parent.joinpath("paper", "figures")
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 10.6,
    "axes.labelsize": 9.8,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2), dpi=300)

    c_min = math.log(5.0) ** 0.25  # 1.1263375...

    # Panel A: Effective exponent constant C(ell) vs ell = log log x
    ells = np.logspace(np.log10(20.0), np.log10(1.2e5), 600)
    c_opt = []
    for ell in ells:
        if ell < 400.0:
            # 3 + P_4(x): ratio ~ ell^(1/4) / 4
            c_opt.append((ell ** 0.25) / 4.0)
        else:
            best = 999.0
            for D in range(4, 22):
                rle = (D ** 4 - 64) * math.log(5.0) + math.log(4.0 * D ** 3)
                diff = rle - ell + 0.25 * math.log(ell)
                if diff > 10.0:
                    break
                val = max(math.exp(diff), (ell ** 0.25) / (D + 1))
                if val < best:
                    best = val
            c_opt.append(best)

    ax1.semilogx(ells, c_opt, "-", color="#2980b9", lw=2.0, label=r"Optimal cutoff $D^*(\ell)$ (ours)")
    ax1.axhline(2.0, color="#c0392b", ls="--", lw=1.9, label="Leshem\u2013Sayag (2026): $C = 2$")
    ax1.axhline(1.13, color="#27ae60", ls="-.", lw=1.7, label=r"Our global all-$x \geq 3$ bound: $C = 1.13$")
    ax1.axhline(c_min, color="#2c3e50", ls=":", lw=1.5, label=r"Exact minimax limit $(\ln 5)^{1/4} \approx 1.1263$")
    ax1.fill_between(ells, 1.13, 2.0, color="#27ae60", alpha=0.08)

    ax1.annotate("", xy=(180, 1.14), xytext=(180, 1.99),
                 arrowprops=dict(arrowstyle="<->", color="#1e8449", lw=1.6))
    ax1.text(240, 1.56, "43.5% global / 43.7% asymp.\nexponent reduction",
             va="center", ha="left",
             bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#27ae60", alpha=0.95),
             fontsize=8.0, color="#1e8449", fontweight="bold")
    ax1.set_xlim(20, 1.2e5)
    ax1.set_ylim(0.45, 2.25)
    ax1.set_xlabel(r"Double-logarithmic height $\ell = \log\log x$")
    ax1.set_ylabel(r"Normalized exponent $\ell^{1/4}\log U(x;D)/\log x$")
    ax1.set_title("(a) Global Constant Collapse ($2 \\to 1.13$)")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.96, fontsize=7.6)

    # Panel B: Sharp minimax cliff at c = (ln 5)^(1/4) for ell = 10^4
    ell0 = 10000.0
    cs = np.linspace(1.06, 2.10, 400)
    tail_branch = cs.copy()
    rem_branch = []
    tot_branch = []
    for c in cs:
        D = (ell0 ** 0.25) / c
        diff = (D ** 4 - 64.0) * math.log(5.0) + math.log(4.0 * D ** 3) - ell0 + 0.25 * math.log(ell0)
        rval = math.exp(min(diff, 20.0))
        rem_branch.append(rval)
        tot_branch.append(max(c, rval))

    ax2.plot(cs, tail_branch, "--", color="#2980b9", lw=1.6, label=r"Diagonal tail $P_{D+1}(x)$: slope $c$")
    ax2.plot(cs, rem_branch, "-.", color="#e67e22", lw=1.6, label="R\u00e9mond collision term $C_D^{\\mathrm{Rem}}$")
    ax2.plot(cs, tot_branch, "-", color="#2c3e50", lw=2.2, label=r"Combined $\max(\log C_D, \log P_{D+1})$")
    ax2.axvline(c_min, color="#c0392b", ls=":", lw=1.5)
    ax2.axvspan(1.06, c_min, color="#c0392b", alpha=0.10, label=r"Super-exponential blowup ($c < (\ln 5)^{1/4}$)")
    ax2.plot([2.0], [2.0], "ro", ms=5.5, zorder=5)
    ax2.annotate("Leshem\u2013Sayag\n($c = 2$)", xy=(2.0, 2.0), xytext=(1.68, 2.45),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
                 fontsize=7.8, color="#c0392b", fontweight="bold")
    ax2.annotate(r"Minimax cliff" + "\n" + r"$(\ln 5)^{1/4}$", xy=(c_min, 1.13), xytext=(1.26, 2.90),
                 arrowprops=dict(arrowstyle="->", color="#2c3e50", lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#2c3e50", alpha=0.95),
                 fontsize=7.8, fontweight="bold")
    ax2.set_xlim(1.06, 2.10)
    ax2.set_ylim(0.0, 3.6)
    ax2.set_xlabel(r"Cutoff constant $c = \ell^{1/4} / D$ (at $\ell = 10^4$)")
    ax2.set_ylabel(r"Normalized log-bound $\ell^{1/4}\log(\cdot)/\log x$")
    ax2.set_title(r"(b) Exact Minimax Phase Cliff at $(\ln 5)^{1/4}$")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.96, fontsize=7.3)

    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig1_remond_minimax_collapse.png"), dpi=300)
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2), dpi=300)

    # Panel A: Centered falling-factorial ratio (n)_k / m^k vs n/k for k=3, 5, 8
    configs = [(3, "#2980b9"), (5, "#27ae60"), (8, "#8e44ad")]
    for k, col in configs:
        ns = np.arange(2 * k, 12 * k + 1)
        ratios = []
        lbs = []
        for n in ns:
            m = n - 0.5 * (k - 1)
            ff = 1.0
            for j in range(k):
                ff *= (n - j) / m
            ratios.append(ff)
            lb = (1.0 - 3.0 * (k * k - 1.0) / (64.0 * m * m)) ** k
            lbs.append(lb)
        ax1.plot(ns / k, ratios, "-", color=col, lw=2.0, label=rf"Exact $(n)_k / m^k$ ($k={k}$)")
        ax1.plot(ns / k, lbs, "--", color=col, lw=1.3, alpha=0.8)

    ax1.axhline(1.0, color="#2c3e50", ls=":", lw=1.3, label=r"Strict upper bound $1$ (Thm. 2(a))")
    ax1.plot([], [], "--", color="#555555", lw=1.3, label=r"Universal LB $(1 - \frac{3(k^2-1)}{64 m^2})^k$")
    ax1.set_xlim(2.0, 12.0)
    ax1.set_ylim(0.84, 1.015)
    ax1.set_xlabel(r"Normalized row index $n / k$ ($n \geq 2k$)")
    ax1.set_ylabel(r"Centered ratio $(n)_k / (n - \frac{k-1}{2})^k$")
    ax1.set_title("(a) Stirling-Centered Falling-Factorial Sandwich")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.96, fontsize=7.6)

    # Panel B: Truncated union error #(union_{k=2}^4 T_k cap [1, x]) - expansion for x in [10^3, 10^6]
    xs = np.unique(np.concatenate([np.logspace(3, 6, 80), np.array([5995.0, 52325.0])]))
    err_bare = []
    err_cent = []
    env_hi = []
    union_k4 = set()
    for k in range(2, 5):
        n = 2 * k
        while True:
            val = math.comb(n, k)
            if val > 1000000:
                break
            union_k4.add(val)
            n += 1
    sorted_k4 = np.array(sorted(union_k4))
    import bisect
    for xv in xs:
        xi = int(xv)
        uk4 = bisect.bisect_right(sorted_k4, xi)
        bare = sum((math.factorial(k) * xi) ** (1.0 / k) for k in range(2, 5))
        delta4 = sum(1 for cval in (120, 210, 1540, 7140) if cval <= xi)
        cent = bare - 13.5 - delta4
        eps_k = sum(3.0 * (k * k - 1.0) / (64.0 * ((math.factorial(k) * xi) ** (1.0 / k))) for k in range(2, 5))
        err_bare.append(uk4 - bare)
        err_cent.append(uk4 - cent)
        env_hi.append(1.5 + eps_k)

    ax2.semilogx(xs, err_bare, "--", color="#c0392b", lw=2.0, label="Leshem\u2013Sayag bare: $\\#(\\bigcup_{k=2}^4 T_k) - \\sum_{k=2}^4 (k!x)^{1/k}$")
    ax2.semilogx(xs, err_cent, "-", color="#27ae60", lw=2.0, label=r"Ours (centered + $\Delta_4$): inside Thm. 2(c) envelope")
    ax2.fill_between(xs, -1.5, env_hi, color="#27ae60", alpha=0.14)
    ax2.axhline(0.0, color="#2c3e50", ls=":", lw=1.0)
    ax2.axhline(-17.5, color="#c0392b", ls=":", lw=1.0, alpha=0.7)
    ax2.text(1.1e4, -14.8, r"Systematic bias $-\frac{27}{2} - \Delta_4(x) = -17.5$ ($x \geq 7140$)", fontsize=7.5, color="#c0392b", fontweight="bold")
    ax2.set_xlim(1e3, 1e6)
    ax2.set_ylim(-21, 9)
    ax2.set_xlabel(r"Threshold $x$")
    ax2.set_ylabel(r"Truncated union error $\#(\bigcup_{k=2}^4 T_k \cap [1,x]) - \mathrm{approx}$")
    ax2.set_title(r"(b) Removal of $O(K^2)$ Bias on $\bigcup_{k=2}^4 T_k$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.96, fontsize=7.4)

    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig2_centered_diagonal_a1_error.png"), dpi=300)
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.2), dpi=300)

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    c_ls = (phi ** 4 / math.sqrt(5.0)) * math.log(phi)
    period = 4.0 * math.log(phi)
    fibs = [0, 1]
    for _ in range(30):
        fibs.append(fibs[-1] + fibs[-2])

    # Compute exact g(b_i) = (log log b_i - log c) / (4 log phi) for i=1..5
    g_bi = []
    deltas = []
    for i in range(1, 9):
        ni = fibs[2 * i + 2] * fibs[2 * i + 3]
        ki = fibs[2 * i] * fibs[2 * i + 3]
        log_bi = math.lgamma(ni + 1) - math.lgamma(ki + 1) - math.lgamma(ni - ki + 1)
        g = (math.log(log_bi) - math.log(c_ls)) / period
        g_bi.append(g)
        deltas.append(i - g)

    # Panel A: Step function #(F cap [1, x]) vs g(x) and floor(g(x)) for g in [0.5, 5.4]
    gs = np.linspace(0.5, 5.4, 800)
    cnt_exact = [sum(1 for gb in g_bi[:5] if gb <= g) for g in gs]
    cnt_floor = np.floor(gs)

    ax1.step(gs, cnt_exact, where="post", color="#2980b9", lw=2.2, label=r"Exact $\#(\mathcal{F} \cap [1, x])$")
    ax1.step(gs, cnt_floor, where="post", color="#e67e22", ls="--", lw=1.7, label=r"Floor $\lfloor g(x) \rfloor$, $g(x)=\frac{\log\log x - \log c}{4\log\varphi}$")
    ax1.fill_between(gs, cnt_floor, cnt_exact, step="post", color="#c0392b", alpha=0.22, label=r"Discrepancy $= 1$ windows (measure $\mu_i \to 0$)")
    ax1.set_xlim(0.5, 5.4)
    ax1.set_ylim(-0.2, 5.6)
    ax1.set_xlabel(r"Normalized double-log coordinate $g(x) = \frac{\log\log x - \log c}{4\log\varphi}$")
    ax1.set_ylabel("Lind\u2013Singmaster count $\\#(\\mathcal{F} \\cap [1, x])$")
    ax1.set_title(r"(a) Sharp $\{0,1\}$ Counting Law ($\forall x \geq 3003$)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.96, fontsize=7.5)

    # Panel B: Super-exponential decay of period-wise failure measure mu_i = delta_i / (4 ln phi)
    is_idx = np.arange(1, 9)
    asymp_mu = [i / (2.0 * c_ls * (phi ** (4 * i))) for i in is_idx]
    ax2.semilogy(is_idx, deltas, "o-", color="#c0392b", lw=2.0, ms=6.0, label=r"Exact failure measure $\mu_i = \frac{\delta_i}{4\log\varphi}$")
    ax2.semilogy(is_idx, asymp_mu, "--", color="#2c3e50", lw=1.7, label=r"Asymptotic law $\frac{i}{2 c \varphi^{4i}}$")
    ax2.annotate(r"$i=1$ ($b_1=3003$):" + "\n" + r"$\mu_1 \approx 0.1211$", xy=(1, deltas[0]), xytext=(1.9, 0.08),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#c0392b", alpha=0.95),
                 fontsize=7.8, color="#c0392b", fontweight="bold")
    ax2.annotate(r"$i=5$: $\mu_5 \approx 1.37\times 10^{-4}$", xy=(5, deltas[4]), xytext=(3.1, 3.0e-5),
                 arrowprops=dict(arrowstyle="->", color="#2c3e50", lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#2c3e50", alpha=0.95),
                 fontsize=7.8, fontweight="bold")
    ax2.set_xlim(0.7, 8.3)
    ax2.set_ylim(1e-7, 0.4)
    ax2.set_xticks(is_idx)
    ax2.set_xlabel("Lind\u2013Singmaster family index $i$")
    ax2.set_ylabel(r"Period failure measure $\mu_i = i - g(b_i)$")
    ax2.set_title(r"(b) Super-Exponential Decay $\mu_i \sim \frac{i}{2 c \varphi^{4i}} \to 0$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.96, fontsize=7.8)

    fig.tight_layout()
    fig.savefig(OUT_DIR.joinpath("fig3_lind_singmaster_binary_law.png"), dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures cleanly in", OUT_DIR)
