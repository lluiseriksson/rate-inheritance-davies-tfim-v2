#!/usr/bin/env python3
"""Generate publication-grade vector figures for ARR-2025-1D8QJ84MY09CNBJ8 (v2)
directly from data/tfim_davies_diagnostics.json.
"""
from __future__ import annotations
import json
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "data" / "tfim_davies_diagnostics.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "savefig.bbox": "tight",
})

COLORS = {4: "#1b9e77", 5: "#d95f02", 6: "#7570b3"}


def get_ed(N: int, coupling: str):
    for row in DATA["ed_strict"]:
        if row["N"] == N and row["coupling"] == coupling:
            return row
    raise KeyError((N, coupling))


def make_fig1() -> None:
    fig, axes = plt.subplots(2, 2, figsize=(9.2, 6.8))

    # (a) Centered ceiling kappa_sup^cent(eps)
    ax = axes[0, 0]
    for N in [4, 5, 6]:
        rx = get_ed(N, "X")["envelopes_B"]
        rz = get_ed(N, "Z")["envelopes_B"]
        eps = sorted(int(k) for k in rx.keys())
        ax.plot(eps, [rx[str(e)]["cent_sup"] for e in eps], "o-", color=COLORS[N], lw=1.7, ms=5,
                label=rf"$N={N},\ \sigma_1^x$")
        ax.plot(eps, [rz[str(e)]["cent_sup"] for e in eps], "s--", color=COLORS[N], lw=1.4, ms=4.5, alpha=0.85,
                label=rf"$N={N},\ \sigma_1^z$")
    ax.set_title(r"(a) Centered ceiling $\kappa_{\sup}^{\circ}(\epsilon)$ (strict $\Delta\omega=0$)")
    ax.set_xlabel(r"Separation $\epsilon = d(j_0, R_\epsilon)$")
    ax.set_ylabel(r"$\kappa_{\sup}^{\circ}(\epsilon)$")
    ax.set_xticks([1, 2, 3, 4, 5])
    ax.legend(ncol=2, frameon=True, framealpha=0.9)

    # (b) Centered floor kappa_perp^cent(eps)
    ax = axes[0, 1]
    for N in [4, 5, 6]:
        rx = get_ed(N, "X")["envelopes_B"]
        rz = get_ed(N, "Z")["envelopes_B"]
        eps = sorted(int(k) for k in rx.keys())
        ax.plot(eps, [rx[str(e)]["cent_perp"] for e in eps], "o-", color=COLORS[N], lw=1.7, ms=5,
                label=rf"$N={N},\ \sigma_1^x$")
        ax.plot(eps, [rz[str(e)]["cent_perp"] for e in eps], "s--", color=COLORS[N], lw=1.4, ms=4.5, alpha=0.85,
                label=rf"$N={N},\ \sigma_1^z$")
    ax.set_title(r"(b) Centered floor $\kappa_{\perp}^{\circ}(\epsilon)$ (strictly monotonic)")
    ax.set_xlabel(r"Separation $\epsilon$")
    ax.set_ylabel(r"$\kappa_{\perp}^{\circ}(\epsilon)$")
    ax.set_xticks([1, 2, 3, 4, 5])
    ax.legend(ncol=2, frameon=True, framealpha=0.9)

    # (c) Uncentered identity-overlap deflation diagnosis at N=6
    ax = axes[1, 0]
    r6x = get_ed(6, "X")["envelopes_B"]
    r6z = get_ed(6, "Z")["envelopes_B"]
    eps6 = [1, 2, 3, 4, 5]
    gap6 = [r["gap_L_Sx"] for r in DATA["bogoliubov_scaling"] if r["N"] == 6][0]
    ax.semilogy(eps6, [r6x[str(e)]["cent_perp"] for e in eps6], "o-", color="#1b9e77", lw=1.8, label=r"Centered $\kappa_\perp^\circ$ ($\sigma_1^x$)")
    ax.semilogy(eps6, [r6z[str(e)]["cent_perp"] for e in eps6], "s-", color="#7570b3", lw=1.8, label=r"Centered $\kappa_\perp^\circ$ ($\sigma_1^z$)")
    ax.semilogy(eps6, [r6x[str(e)]["raw_perp"] for e in eps6], "o--", color="#1b9e77", alpha=0.75, lw=1.4, label=r"Raw $\kappa_\perp^{\mathrm{raw}}$ ($\sigma_1^x$, $32\times$ deflated)")
    ax.semilogy(eps6, [r6z[str(e)]["raw_perp"] for e in eps6], "s--", color="#7570b3", alpha=0.75, lw=1.4, label=r"Raw $\kappa_\perp^{\mathrm{raw}}$ ($\sigma_1^z$, $36\times$ deflated)")
    ax.axhline(gap6, color="#d95f02", ls=":", lw=1.7, label=rf"Exact $\mathrm{{gap}}(\mathcal{{L}}_{{\sigma_1^x}}) = {gap6:.4f}$")
    ax.set_title(r"(c) Identity-overlap deflation at $N=6$ ($\mathbf{1}\notin\mathcal{B}_\epsilon$)")
    ax.set_xlabel(r"Separation $\epsilon$")
    ax.set_ylabel(r"Spectral floor (log scale)")
    ax.set_xticks(eps6)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.5)

    # (d) Coarse-graining defect at N=6, S_1 = sigma_1^z
    ax = axes[1, 1]
    strict_6z = get_ed(6, "Z")
    c05 = [r for r in DATA["ed_coarse_N6"] if r["coupling"] == "Z" and abs(r["dw"] - 0.05) < 1e-6][0]
    c10 = [r for r in DATA["ed_coarse_N6"] if r["coupling"] == "Z" and abs(r["dw"] - 0.10) < 1e-6][0]
    rows_dw = [strict_6z, c05, c10]
    x_pos = np.arange(3)
    w = 0.25
    gdef = [max(r["gibbs_defect_L1"], 1e-16) for r in rows_dw]
    asym = [max(r["kms_asymmetry_max"], 1e-16) for r in rows_dw]
    pinch = [max(r["pinching_comm_defect"], 1e-16) for r in rows_dw]
    ax.bar(x_pos - w, gdef, width=w, color="#1b9e77", label=r"$\|\mathcal{L}_{\Delta\omega}(\sigma)\|_1$")
    ax.bar(x_pos, asym, width=w, color="#d95f02", label=r"KMS asymmetry")
    ax.bar(x_pos + w, pinch, width=w, color="#7570b3", label=r"$\|[\mathcal{D}^\dagger_{\Delta\omega},\Delta]\|_F$")
    ax.set_yscale("log")
    ax.set_ylim(1e-16, 2.0)
    ax.set_xticks(x_pos)
    ax.set_xticklabels([r"$\Delta\omega=0$" + "\n(strict)", r"$\Delta\omega=0.05$", r"$\Delta\omega=0.10$"])
    ax.set_ylabel("Defect magnitude (log scale)")
    ax.set_title(r"(d) Finite-$\Delta\omega$ defects ($N=6,\ S_1=\sigma_1^z$)")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig1_envelopes_and_monotonicity.pdf")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.8))

    bog = DATA["bogoliubov_scaling"]
    Ns = np.array([r["N"] for r in bog], dtype=float)
    maxG = np.array([r["max_Gamma_Sx"] for r in bog])
    r_sx = np.array([r["rate_sigmaN_z_Sx"] for r in bog])
    r_sz = np.array([r["rate_sigmaN_z_Sz"] for r in bog])
    r_sz_w0 = np.array([r["rate_sigmaN_z_Sz_w0"] for r in bog])
    gap_sx = np.array([r["gap_L_Sx"] for r in bog])

    ax1.loglog(Ns, maxG, "o-", color="#1b9e77", lw=1.6, ms=4.5, label=r"$\max_k \Gamma_k$ ($\sigma_1^x$, $\sim N^{-1}$)")
    ax1.loglog(Ns, r_sx, "^-", color="#66a61e", lw=1.4, ms=4.5, label=r"$r(\sigma_N^z;\,\sigma_1^x)$ ($\sim N^{-1}$)")
    ax1.loglog(Ns, r_sz, "s-", color="#7570b3", lw=1.6, ms=4.5, label=r"$r(\sigma_N^z;\,\sigma_1^z)$ ($\sim N^{-1}$)")
    ax1.loglog(Ns, r_sz_w0, "D--", color="#e7298a", lw=1.5, ms=4.0, label=r"$r_{\omega=0}(\sigma_N^z;\,\sigma_1^z)$ ($\sim N^{-2}$)")
    ax1.loglog(Ns, gap_sx, "v-", color="#d95f02", lw=1.7, ms=4.5, label=r"$\mathrm{gap}(\mathcal{L}_{\sigma_1^x})$ ($\sim N^{-3}$)")

    # Reference slopes
    Nref = np.array([6.0, 48.0])
    ax1.loglog(Nref, 4.8 / Nref, ":", color="black", alpha=0.55, lw=1.0)
    ax1.loglog(Nref, 1.8 / (Nref ** 2), ":", color="black", alpha=0.55, lw=1.0)
    ax1.loglog(Nref, 13.0 / (Nref ** 3), ":", color="black", alpha=0.55, lw=1.0)
    ax1.text(30, 0.21, r"$\propto N^{-1}$", fontsize=8, color="#333333")
    ax1.text(28, 0.0033, r"$\propto N^{-2}$", fontsize=8, color="#333333")
    ax1.text(26, 0.00018, r"$\propto N^{-3}$", fontsize=8, color="#333333")

    ax1.set_title(r"(a) Exact Bogoliubov $1/N$ dilution ($N=4\dots 48$)")
    ax1.set_xlabel(r"Chain length $N$")
    ax1.set_ylabel(r"Strict-secular decoherence rate")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)

    # (b) Spatial delocalization w_{>d}(omega)
    for N in [4, 5, 6]:
        rz = get_ed(N, "Z")["delocalization"]
        d0 = sorted(int(k) for k in rz["omega_0"]["w_gt_d"].keys())
        ax2.plot(d0, [rz["omega_0"]["w_gt_d"][str(d)] for d in d0], "o-", color=COLORS[N], lw=1.7, ms=5,
                 label=rf"$N={N},\ \omega=0$ ($\sigma_1^z$)")
        d1 = sorted(int(k) for k in rz["dominant_pos_omega"]["w_gt_d"].keys())
        ax2.plot(d1, [rz["dominant_pos_omega"]["w_gt_d"][str(d)] for d in d1], "s--", color=COLORS[N], lw=1.3, ms=4.2, alpha=0.8,
                 label=rf"$N={N},\ |\omega|>0$ dom.")
    ax2.axhline(1.0, color="black", ls=":", lw=1.1, alpha=0.6, label=r"Pythagorean ceiling $w_{>d}\leq 1$")
    ax2.set_title(r"(b) Secular jump delocalization $w_{>d}(\omega)$")
    ax2.set_xlabel(r"Cut distance $d$ from coupling site $j_0=1$")
    ax2.set_ylabel(r"Relative tail weight $w_{>d}(\omega)$")
    ax2.set_xticks([1, 2, 3, 4, 5])
    ax2.set_ylim(0.42, 1.05)
    ax2.legend(loc="lower left", ncol=2, frameon=True, framealpha=0.92, fontsize=7.3)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig2_bogoliubov_scaling_and_deloc.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("Generated fig1_envelopes_and_monotonicity.pdf and fig2_bogoliubov_scaling_and_deloc.pdf")
