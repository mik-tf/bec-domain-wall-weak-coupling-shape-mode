#!/usr/bin/env python3
"""Generate publication-grade PDF and PNG figures for paper.md and intro/intro.md."""
import math
from pathlib import Path
import numpy as np
from scipy.integrate import solve_bvp
from scipy.optimize import brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

PAPER_DIR = Path(__file__).resolve().parent.parent
FIG_DIR = PAPER_DIR / "figures"
INTRO_FIG_DIR = PAPER_DIR / "intro" / "figures"


def style_rc():
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 10.5,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.6,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "axes.linewidth": 0.8,
        "lines.linewidth": 1.7,
        "figure.dpi": 150,
    })


def solve_beta(beta, T=22.0, n_pts=450, prev=None):
    """Solve coupled profile + shape-mode BVP in scaled t = sqrt(2d) x coordinates."""
    d = beta - 1.0
    t_grid = np.linspace(0.0, T, n_pts)
    if prev is not None:
        E_prev, sol_prev = prev
        y_init = sol_prev.sol(t_grid)
        E_init = min(E_prev + 0.04, 1.92)
    else:
        th = np.tanh(t_grid)
        u_g = np.sqrt(0.5 * np.maximum(1.0 - th, 1e-16))
        v_g = np.sqrt(0.5 * (1.0 + th))
        if d >= 1.5:
            u_g = 0.5 * (1.0 - th)
            v_g = 0.5 * (1.0 + th)
        up_g = np.gradient(u_g, t_grid)
        vp_g = np.gradient(v_g, t_grid)
        a_g = -th * v_g * np.exp(-0.08 * d * t_grid)
        z_g = th * u_g * np.exp(-0.08 * d * t_grid)
        ap_g = np.gradient(a_g, t_grid)
        zp_g = np.gradient(z_g, t_grid)
        sc = ap_g[0] if abs(ap_g[0]) > 1e-6 else 1.0
        a_g /= sc; z_g /= sc; ap_g /= sc; zp_g /= sc
        y_init = np.vstack([u_g, up_g, v_g, vp_g, a_g, ap_g, z_g, zp_g])
        E_init = 1.5 if abs(beta - 3.0) < 0.5 else (d * (1.0 - 0.015 * d**2) if d < 1.2 else min(d - 0.1, 1.5))

    def ode(t, y, p):
        E = p[0]
        u, up, v, vp, a, ap, z, zp = y
        m = 1.0 - (u**2 + v**2)
        upp = u * (v**2 - m / d)
        vpp = v * (u**2 - m / d)
        V11 = (3.0 * u**2 + beta * v**2 - 1.0 - E) / d
        V22 = (3.0 * v**2 + beta * u**2 - 1.0 - E) / d
        V12 = (2.0 * beta * u * v) / d
        app = V11 * a + V12 * z
        zpp = V12 * a + V22 * z
        return np.vstack([up, upp, vp, vpp, ap, app, zp, zpp])

    def bc(ya, yb, p):
        E = p[0]
        k1 = math.sqrt(max(1e-16, (d - E) / d))
        k2 = math.sqrt(max(1e-16, (2.0 - E) / d))
        return np.array([
            ya[0] - ya[2],
            ya[1] + ya[3],
            ya[4] - ya[6],
            ya[5] + ya[7],
            ya[5] - 1.0,
            yb[1] + yb[0],
            yb[3] + math.sqrt(2.0 / d) * (yb[2] - 1.0),
            yb[5] + k1 * yb[4],
            yb[7] + k2 * yb[6],
        ])

    sol = solve_bvp(ode, bc, t_grid, y_init, p=[E_init], tol=2e-8, max_nodes=12000)
    assert sol.success, f"BVP failed at beta={beta}: {sol.message}"
    return float(sol.p[0]), sol


def solve_branch(betas):
    """Solve shape-mode branch across betas using continuation above beta = 3."""
    Es = []
    prev_high = None
    for b in sorted(betas):
        if b < 3.0:
            E_b, _ = solve_beta(b)
        else:
            E_b, sol_b = solve_beta(b, T=34.0, n_pts=800, prev=prev_high)
            prev_high = (E_b, sol_b)
        Es.append((b, E_b))
    E_map = dict(Es)
    return [E_map[b] for b in betas]


def make_fig1():
    x = np.linspace(-4.2, 4.2, 600)
    th = np.tanh(x)
    sh = 1.0 / np.cosh(x)
    f1 = 0.5 * (1.0 - th)
    f2 = 0.5 * (1.0 + th)
    Vdiff = 2.0 - 3.0 * sh**2
    phi0 = sh**2
    phi1 = th * sh
    phir = 2.0 - 3.0 * sh**2

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): beta = 3 profiles and decoupled difference-channel potential
    ax1.plot(x, f1, color="#1d4e89", label=r"$f_1(x) = \frac{1}{2}(1 - \tanh x)$")
    ax1.plot(x, f2, color="#008080", label=r"$f_2(x) = \frac{1}{2}(1 + \tanh x)$")
    ax1.plot(x, Vdiff, color="#d97706", linewidth=1.9, label=r"$V_{\mathrm{diff}}(x) = 2 - 3\,\mathrm{sech}^2 x$")
    ax1.axhline(2.0, color="#64748b", linestyle=":", linewidth=1.2, label=r"Continuum edge $E_{\mathrm{edge}} = 2$")
    # Plot horizontal eigenvalue segments inside well
    x_e0 = np.arccosh(math.sqrt(1.5))
    ax1.plot([-x_e0, x_e0], [0.0, 0.0], color="#1e293b", linestyle="--", linewidth=1.4)
    x_e1 = np.arccosh(math.sqrt(6.0))
    ax1.plot([-x_e1, x_e1], [1.5, 1.5], color="#b91c1c", linestyle="--", linewidth=1.6)
    ax1.text(0.0, -0.22, r"$E_0 = 0$", ha="center", va="top", fontsize=9, color="#1e293b")
    ax1.text(0.0, 1.56, r"$E_1 = \frac{3}{2}$", ha="center", va="bottom", fontsize=9, color="#b91c1c")
    ax1.set_xlim(-4.2, 4.2)
    ax1.set_ylim(-1.25, 2.38)
    ax1.set_xlabel(r"Spatial coordinate $x$")
    ax1.set_ylabel(r"Profile / Potential amplitude")
    ax1.set_title(r"(a) Exact $\beta = 3$ wall profiles and difference-channel well")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")
    ax1.grid(alpha=0.22, linewidth=0.5)

    # Panel (b): Exact beta = 3 eigenmodes and threshold resonance
    ax2.axhline(0.0, color="#94a3b8", linewidth=0.7)
    ax2.plot(x, phi0, color="#1d4e89", label=r"Translation zero mode $\phi_0 = \mathrm{sech}^2 x$ ($E_0 = 0$)")
    ax2.plot(x, phi1, color="#b91c1c", label=r"Shape mode $\phi_1 = \tanh x\,\mathrm{sech}\,x$ ($E_1 = \frac{3}{2}$)")
    ax2.plot(x, phir, color="#7c3aed", linestyle="--", label=r"Threshold resonance $\phi_{\mathrm{res}} = 2 - 3\,\mathrm{sech}^2 x$ ($E = 2$)")
    ax2.axhline(2.0, color="#64748b", linestyle=":", linewidth=1.1)
    ax2.text(3.95, 2.06, r"$\phi_{\mathrm{res}}(\pm\infty) = 2$", ha="right", va="bottom", fontsize=8.5, color="#475569")
    ax2.set_xlim(-4.2, 4.2)
    ax2.set_ylim(-1.25, 2.38)
    ax2.set_xlabel(r"Spatial coordinate $x$")
    ax2.set_ylabel(r"Difference-channel amplitude")
    ax2.set_title(r"(b) Exact $\beta = 3$ discrete modes and threshold resonance")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.96, edgecolor="#cbd5e1")
    ax2.grid(alpha=0.22, linewidth=0.5)

    out_pdf = FIG_DIR / "fig1_beta3_spectrum_and_modes.pdf"
    out_png = FIG_DIR / "fig1_beta3_spectrum_and_modes.png"
    fig.savefig(out_pdf)
    fig.savefig(out_png, dpi=180)
    plt.close(fig)


def make_fig2():
    # Compute w_d(t) = (1 - S_d(t))/d at d in {0.20, 0.05, 0.01}
    t_dense = np.linspace(-6.0, 6.0, 400)
    w_lim = 0.75 / np.cosh(t_dense)**2
    barrier = 2.0 / np.cosh(0.5 * t_dense)**2

    curves = []
    q_pts = []
    for d in [0.20, 0.05, 0.01]:
        _, sol = solve_beta(1.0 + d, T=26.0, n_pts=420)
        t_pos = sol.x
        S_pos = sol.y[0]**2 + sol.y[2]**2
        w_pos = (1.0 - S_pos) / d
        t_full = np.concatenate([-t_pos[:0:-1], t_pos])
        w_full = np.concatenate([w_pos[:0:-1], w_pos])
        curves.append((d, t_full, w_full))

    for d in [0.20, 0.10, 0.05, 0.02, 0.01, 0.005]:
        _, sol = solve_beta(1.0 + d, T=26.0, n_pts=480)
        t_g = sol.x
        u_g, v_g = sol.y[0], sol.y[2]
        S_g = u_g**2 + v_g**2
        w_g = (1.0 - S_g) / d
        h_g = (u_g**2 - v_g**2) / S_g
        Sp_t = np.gradient(S_g, t_g)
        integrand = (2.0 * w_g**2 - S_g * w_g - (Sp_t**2 / S_g) / d) * h_g**2
        q_val = 2.0 * float(np.trapz(integrand, t_g))
        q_pts.append((d, q_val))

    # Eigenvalue branch E(beta) across [1.01, 10]
    betas = [1.01, 1.02, 1.05, 1.10, 1.20, 1.35, 1.50, 1.75, 2.0, 2.5, 3.0, 3.25, 3.5, 4.0, 5.0, 6.0, 8.0, 10.0]
    Es = solve_branch(betas)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): w_d(t) convergence and uniform barrier
    colors = ["#0284c7", "#0f766e", "#1d4e89"]
    for (d, t_f, w_f), col in zip(curves, colors):
        ax1.plot(t_f, w_f, color=col, label=rf"$w_d(t)$ at $d = {d:.2f}$")
    ax1.plot(t_dense, w_lim, color="#111827", linestyle="--", linewidth=1.8, label=r"Limit $\frac{3}{4}\,\mathrm{sech}^2 t$")
    ax1.plot(t_dense, barrier, color="#dc2626", linestyle=":", linewidth=1.6, label=r"Uniform barrier $2\,\mathrm{sech}^2(t/2)$")
    ax1.set_xlim(-5.5, 5.5)
    ax1.set_ylim(-0.04, 2.18)
    ax1.set_xlabel(r"Scaled coordinate $t = \sqrt{2d}\,x$")
    ax1.set_ylabel(r"Normalized radial defect $w_d(t) = (1 - S_d)/d$")
    ax1.set_title(r"(a) Uniform $O(d)$ radius defect convergence and barrier")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.96, edgecolor="#cbd5e1", fontsize=8.2)
    ax1.grid(alpha=0.22, linewidth=0.5)

    # Inset showing Q_core / d -> -1/5 (use title instead of ylabel so left ticks stay clean)
    ins = ax1.inset_axes([0.11, 0.56, 0.28, 0.34])
    ds = [p[0] for p in q_pts]
    qs = [p[1] for p in q_pts]
    ins.plot(ds, qs, "o-", color="#0f766e", markersize=4.0, linewidth=1.3)
    ins.axhline(-0.2, color="#b91c1c", linestyle="--", linewidth=1.1)
    ins.text(0.115, -0.193, r"$-1/5$", color="#b91c1c", fontsize=8.0, va="bottom")
    ins.set_xlim(-0.005, 0.22)
    ins.set_ylim(-0.29, -0.15)
    ins.set_title(r"Core quotient $Q_{\mathrm{core}}/d$", fontsize=8.0, pad=3)
    ins.set_xlabel(r"$d = \beta - 1$", fontsize=7.6)
    ins.tick_params(labelsize=7.3)
    ins.grid(alpha=0.22, linewidth=0.4)

    # Panel (b): E(beta) vs continuum edge min(2, beta - 1)
    b_edge = np.linspace(1.0, 10.0, 300)
    edge = np.minimum(2.0, b_edge - 1.0)
    # Translucent highlight on illustrative sample window near beta = 1+ (Theorem 1.2 holds for sufficiently small d)
    ax2.axvspan(1.0, 1.35, color="#0d9488", alpha=0.14, zorder=1)
    ax2.axvline(1.35, color="#0d9488", linestyle="-.", linewidth=0.9, alpha=0.7, zorder=2)
    ax2.plot(b_edge, edge, color="#d97706", linestyle="--", linewidth=1.8, zorder=3, label=r"Continuum edge $\min(2, \beta - 1)$")
    ax2.plot(betas, Es, "o-", color="#1d4e89", markersize=4.2, linewidth=1.8, zorder=4, label=r"Shape-mode eigenvalue $E(\beta)$")
    ax2.plot([3.0], [1.5], marker="o", markersize=8.5, color="#d97706", markeredgecolor="#1e293b", markeredgewidth=1.0, zorder=5, label=r"Exact point $(\beta, E) = (3, \frac{3}{2})$")
    ax2.text(1.75, 0.30, "Sample weak-coupling window\n(Theorem 1.2 holds for small $d$)", fontsize=8.0, color="#0f766e", ha="left", va="bottom")
    ax2.set_xlim(1.0, 10.1)
    ax2.set_ylim(-0.05, 2.22)
    ax2.set_xlabel(r"Interspecies coupling $\beta$")
    ax2.set_ylabel(r"Eigenvalue $E$ of $L_+$")
    ax2.set_title(r"(b) Discrete shape mode strictly below continuum edge")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#cbd5e1", fontsize=8.3)
    ax2.grid(alpha=0.22, linewidth=0.5)

    out_pdf = FIG_DIR / "fig2_weak_coupling_and_branch.pdf"
    out_png = FIG_DIR / "fig2_weak_coupling_and_branch.png"
    fig.savefig(out_pdf)
    fig.savefig(out_png, dpi=180)
    plt.close(fig)


def make_intro_fig():
    x = np.linspace(-4.0, 4.0, 500)
    sh = 1.0 / np.cosh(x)
    th = np.tanh(x)
    Vdiff = 2.0 - 3.0 * sh**2
    phi1 = th * sh

    betas = [1.01, 1.02, 1.05, 1.10, 1.20, 1.35, 1.50, 1.75, 2.0, 2.5, 3.0, 3.25, 3.5, 4.0, 5.0, 6.0, 8.0, 10.0]
    Es = solve_branch(betas)
    b_edge = np.linspace(1.0, 10.0, 300)
    edge = np.minimum(2.0, b_edge - 1.0)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    ax1.plot(x, Vdiff, color="#d97706", linewidth=1.9, label=r"Effective wall well $V_{\mathrm{diff}}(x)$ ($\beta = 3$)")
    ax1.axhline(2.0, color="#64748b", linestyle=":", linewidth=1.3, label=r"Escape threshold $E_{\mathrm{edge}} = 2$")
    ax1.plot(x, 1.5 + 0.55 * phi1, color="#b91c1c", linewidth=1.8, label=r"Trapped shape mode at $E_1 = \frac{3}{2}$")
    ax1.axhline(1.5, color="#b91c1c", linestyle="--", linewidth=0.9, alpha=0.55)
    ax1.fill_between(x, Vdiff, 2.0, where=(Vdiff < 2.0), color="#d97706", alpha=0.14)
    ax1.set_xlim(-4.0, 4.0)
    ax1.set_ylim(-1.2, 2.4)
    ax1.set_xlabel(r"Position across domain wall $x$")
    ax1.set_ylabel(r"Potential / Mode level")
    ax1.set_title(r"(a) Exact internal shape mode trapped in the $\beta = 3$ wall")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")
    ax1.grid(alpha=0.22, linewidth=0.5)

    ax2.axvspan(1.0, 1.35, color="#0d9488", alpha=0.14, zorder=1)
    ax2.axvline(1.35, color="#0d9488", linestyle="-.", linewidth=0.9, alpha=0.7, zorder=2)
    ax2.plot(b_edge, edge, color="#d97706", linestyle="--", linewidth=1.8, zorder=3, label=r"Continuum edge $\min(2, \beta - 1)$")
    ax2.plot(betas, Es, "o-", color="#1d4e89", markersize=4.2, linewidth=1.8, zorder=4, label=r"Shape-mode eigenvalue $E(\beta)$")
    ax2.plot([3.0], [1.5], marker="o", markersize=8.5, color="#d97706", markeredgecolor="#1e293b", markeredgewidth=1.0, zorder=5, label=r"Exact solved level $(3, \frac{3}{2})$")
    ax2.text(1.75, 0.25, "No lower birth gap:\nmode exists right above $\\beta = 1$", fontsize=8.3, color="#0f766e", ha="left", va="bottom")
    ax2.set_xlim(1.0, 10.1)
    ax2.set_ylim(-0.05, 2.22)
    ax2.set_xlabel(r"Coupling ratio $\beta$")
    ax2.set_ylabel(r"Eigenvalue $E$")
    ax2.set_title(r"(b) Immediate shape-mode existence for $\beta \to 1^+$")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")
    ax2.grid(alpha=0.22, linewidth=0.5)

    out_pdf = INTRO_FIG_DIR / "fig1_bec_wall_overview.pdf"
    out_png = INTRO_FIG_DIR / "fig1_bec_wall_overview.png"
    fig.savefig(out_pdf)
    fig.savefig(out_png, dpi=180)
    plt.close(fig)


def main():
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)
    style_rc()
    make_fig1()
    make_fig2()
    make_intro_fig()
    print("Generated all figures cleanly.")


if __name__ == "__main__":
    main()
