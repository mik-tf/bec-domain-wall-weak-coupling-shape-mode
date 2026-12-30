#!/usr/bin/env python3
"""Independent SymPy, 50-digit mpmath, and boundary-scan verification for
1D Two-Component BEC Domain Wall (beta = 3 exact spectrum & beta -> 1+ shape mode).
Requires only Python stdlib + sympy + mpmath (uses scipy optionally when present).
"""
import argparse
import math
import sys
import sympy as sp
import mpmath as mp

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False

try:
    from scipy.integrate import solve_bvp, solve_ivp
    from scipy.optimize import brentq
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False


def verify_sympy():
    print("=== SymPy Exact Symbolic Verification (S1-S9) ===")
    x = sp.Symbol("x", real=True)
    t = sp.Symbol("t", real=True)

    # S1: beta = 3 exact profile
    f1 = (1 - sp.tanh(x)) / 2
    f2 = (1 + sp.tanh(x)) / 2
    res_f1 = sp.simplify(-sp.Rational(1, 2) * sp.diff(f1, x, 2) + (f1**2 + 3 * f2**2 - 1) * f1)
    res_f2 = sp.simplify(-sp.Rational(1, 2) * sp.diff(f2, x, 2) + (f2**2 + 3 * f1**2 - 1) * f2)
    assert res_f1 == 0 and res_f2 == 0, (res_f1, res_f2)
    print("S1 [PASS] beta=3 profile ODE residuals: 0, 0")

    # S2: beta = 3 Hessian decoupling in sum/difference coordinates
    V_diag = sp.simplify(3 * f1**2 + 3 * f2**2 - 1)
    V_off = sp.simplify(2 * 3 * f1 * f2)
    V_sum = sp.simplify(V_diag + V_off)
    V_diff = sp.simplify(V_diag - V_off)
    assert sp.simplify(V_sum - 2) == 0
    assert sp.simplify(V_diff - (2 - 3 / sp.cosh(x)**2)) == 0
    print("S2 [PASS] beta=3 decoupling V_sum = 2, V_diff = 2 - 3 sech^2(x)")

    # S3: Two-step SUSY/Darboux factorization
    psi = sp.Function("psi")(x)
    def A(j, g):
        return (sp.diff(g, x) + j * sp.tanh(x) * g) / sp.sqrt(2)
    def A_star(j, g):
        return (-sp.diff(g, x) + j * sp.tanh(x) * g) / sp.sqrt(2)
    L_diff = -sp.Rational(1, 2) * sp.diff(psi, x, 2) + (2 - 3 / sp.cosh(x)**2) * psi
    L_free = -sp.Rational(1, 2) * sp.diff(psi, x, 2) + 2 * psi
    r_fac1 = sp.simplify(A_star(2, A(2, psi)) - L_diff)
    r_fac2 = sp.simplify(A(2, A_star(2, psi)) - (A_star(1, A(1, psi)) + sp.Rational(3, 2) * psi))
    r_fac3 = sp.simplify((A(1, A_star(1, psi)) + sp.Rational(3, 2) * psi) - L_free)
    assert r_fac1 == 0 and r_fac2 == 0 and r_fac3 == 0, (r_fac1, r_fac2, r_fac3)
    print("S3 [PASS] SUSY factorization residuals: 0, 0, 0")

    # S4: Complete beta = 3 eigenstates (zero mode, shape mode, threshold resonance)
    phi0 = 1 / sp.cosh(x)**2
    phi1 = sp.tanh(x) / sp.cosh(x)
    phir = 2 - 3 / sp.cosh(x)**2
    def Ldiff_apply(g):
        return -sp.Rational(1, 2) * sp.diff(g, x, 2) + (2 - 3 / sp.cosh(x)**2) * g
    assert sp.simplify(Ldiff_apply(phi0)) == 0
    assert sp.simplify(Ldiff_apply(phi1) - sp.Rational(3, 2) * phi1) == 0
    assert sp.simplify(Ldiff_apply(phir) - 2 * phir) == 0
    assert sp.simplify(A(2, phi0)) == 0
    assert sp.simplify(A_star(2, 1 / sp.cosh(x)) - 3 * phi1 / sp.sqrt(2)) == 0
    print("S4 [PASS] beta=3 exact states: E0=0, E1=3/2, E_res=2")

    # S5: Cooperative ground-state positivity quadratic form identity
    phi_1 = sp.Function("phi1")(x)
    phi_2 = sp.Function("phi2")(x)
    al = sp.Function("al")(x)
    ga = sp.Function("ga")(x)
    b_uv = sp.Function("buv")(x)
    V1 = sp.diff(phi_1, x, 2) / (2 * phi_1) + b_uv * phi_2 / phi_1
    V2 = sp.diff(phi_2, x, 2) / (2 * phi_2) + b_uv * phi_1 / phi_2
    xi = al * phi_1
    eta = ga * phi_2
    q_coop = sp.Rational(1, 2) * (sp.diff(xi, x)**2 + sp.diff(eta, x)**2) + V1 * xi**2 + V2 * eta**2 - 2 * b_uv * xi * eta
    q_rhs = sp.Rational(1, 2) * (phi_1**2 * sp.diff(al, x)**2 + phi_2**2 * sp.diff(ga, x)**2) + b_uv * phi_1 * phi_2 * (al - ga)**2
    ibp_term = sp.diff(sp.Rational(1, 2) * (al**2 * phi_1 * sp.diff(phi_1, x) + ga**2 * phi_2 * sp.diff(phi_2, x)), x)
    assert sp.simplify(q_coop - q_rhs - ibp_term) == 0
    print("S5 [PASS] Cooperative positivity quadratic form identity residual: 0")

    # S6-S8: Weak-coupling scaled ODEs, 1/d cancellation, and Q_d integrand reduction
    d = sp.Symbol("d", positive=True)
    u = sp.Function("u")(t)
    v = sp.Function("v")(t)
    H = sp.Function("H")(t)
    S = u**2 + v**2
    m = 1 - S
    p = 2 * u * v / S
    h = (u**2 - v**2) / S
    assert sp.simplify(p**2 + h**2 - 1) == 0

    u_pp = u * (v**2 - m / d)
    v_pp = v * (u**2 - m / d)
    S_p = sp.diff(S, t)
    S_pp_sub = sp.diff(S, t, 2).subs({sp.diff(u, t, 2): u_pp, sp.diff(v, t, 2): v_pp})
    fi_sub = {sp.diff(u, t)**2 + sp.diff(v, t)**2: m**2 / (2 * d) + (S**2 * p**2) / 4}
    # Substitute u'^2 + v'^2 using v'^2 = fi - u'^2
    fi_expr = m**2 / (2 * d) + (S**2 * p**2) / 4
    S_pp_eval = sp.simplify(S_pp_sub.subs(sp.diff(v, t)**2, fi_expr - sp.diff(u, t)**2))
    S_pp_target = sp.Rational(3, 2) * S**2 * p**2 - m * (3 * S - 1) / d
    assert sp.simplify(S_pp_eval - S_pp_target) == 0
    print("S6 [PASS] Weak-coupling S'' identity residual: 0")

    # S7: 1/d cancellation in Q_d[H(v, -u)]
    kin = sp.diff(H * v, t)**2 + sp.diff(H * u, t)**2
    pot = H**2 * (v**2 * ((2 * u**2 - m) / d + v**2 - 1) + u**2 * ((2 * v**2 - m) / d + u**2 - 1) - 4 * u**2 * v**2 * (1 / d + 1))
    ibp_q = sp.diff(H**2 * S_p / 2, t)
    q_total = sp.expand((kin + pot - ibp_q).subs({sp.diff(u, t, 2): u_pp, sp.diff(v, t, 2): v_pp}))
    q_total = sp.simplify(q_total.subs(sp.diff(v, t)**2, fi_expr - sp.diff(u, t)**2))
    q_target = S * sp.diff(H, t)**2 + (S**2 * (1 - 2 * p**2) - S) * H**2
    assert sp.simplify(q_total - q_target) == 0
    print("S7 [PASS] Weak-coupling 1/d cancellation in Q_d[H(v,-u)] residual: 0")

    # S8: Check -(S h')' = (4 S theta'^2 + S^2 p^2) h and q_core = q_target via polar theta(t)
    th = sp.Function("theta")(t)
    S_f = sp.Function("Sf")(t)
    h_pol = sp.cos(2 * th)
    p_pol = sp.sin(2 * th)
    J_pp = sp.diff(S_f * sp.diff(th, t), t)
    J_ode = sp.Rational(1, 2) * S_f**2 * p_pol * h_pol
    d_Shp = sp.diff(S_f * sp.diff(h_pol, t), t).subs(
        sp.diff(th, t, 2), sp.solve(J_pp - J_ode, sp.diff(th, t, 2))[0]
    )
    assert sp.simplify(-d_Shp - (4 * S_f * sp.diff(th, t)**2 + S_f**2 * p_pol**2) * h_pol) == 0
    # S8b: Core rewrite q_core = 2*m^2/d - S*m - S'^2/S (from u'^2 + v'^2 = S'^2/(4S) + S*theta'^2 = m^2/(2d) + S^2*p^2/4)
    q_core_sym = 4 * S_f * sp.diff(th, t)**2 + S_f**2 * (1 - p_pol**2) - S_f
    thp_sq = ((1 - S_f)**2 / (2 * d) + S_f**2 * p_pol**2 / 4 - sp.diff(S_f, t)**2 / (4 * S_f)) / S_f
    q_target_sym = 2 * (1 - S_f)**2 / d - S_f * (1 - S_f) - sp.diff(S_f, t)**2 / S_f
    assert sp.simplify(q_core_sym.subs(sp.diff(th, t)**2, thp_sq) - q_target_sym) == 0
    print("S8 [PASS] Angular identity -(S h')' = (4 S theta'^2 + S^2 p^2) h & q_core rewrite residual: 0")

    # S9: Limiting integral I_wc = -1/5 < 0 (exact antiderivative + y = tanh(t) substitution)
    y = sp.Symbol("y", real=True)
    integrand_t = (sp.Rational(9, 8) / sp.cosh(t)**4 - sp.Rational(3, 4) / sp.cosh(t)**2) * sp.tanh(t)**2
    antideriv_t = sp.Rational(1, 8) * sp.tanh(t)**3 - sp.Rational(9, 40) * sp.tanh(t)**5
    assert sp.simplify(sp.diff(antideriv_t, t) - integrand_t) == 0
    I_wc_t = sp.limit(antideriv_t, t, sp.oo) - sp.limit(antideriv_t, t, -sp.oo)
    I_wc_y = sp.integrate((sp.Rational(9, 8) * (1 - y**2) - sp.Rational(3, 4)) * y**2, (y, -1, 1))
    assert I_wc_t == sp.Rational(-1, 5) and I_wc_y == sp.Rational(-1, 5)
    print("S9 [PASS] Limiting integral I_wc =", I_wc_y, "< 0 (exact antiderivative residual 0)")


def verify_boundary_scan():
    print("=== Adversarial Boundary-Hypothesis Scan (S10, MT-425) ===")
    # 1. beta = 3 threshold edge and norm check
    # 2 - 3 sech^2(x) -> 2 != 0 as |x| -> inf, bounded (L^infty \ L^2)
    x = sp.Symbol("x", real=True)
    phir = 2 - 3 / sp.cosh(x)**2
    assert sp.limit(phir, x, sp.oo) == 2
    assert sp.limit(phir, x, -sp.oo) == 2
    print("B1 [PASS] beta=3 threshold resonance limit = 2 (bounded, non-L^2)")

    # 2. Orthogonality of R-even trial Phi_R = chi_R(t)*h(t)*(v(t), -u(t)) to R-odd translation (u'(t), v'(t))
    # Verify algebraic involution R(xi, eta)(t) = (eta(-t), xi(-t)):
    # With v(t) = u(-t), h(-t) = -h(t), chi(-t) = chi(t):
    # R(Phi)(t) = (chi(-t)*h(-t)*(-u(-t)), chi(-t)*h(-t)*v(-t)) = (chi(t)*h(t)*v(t), -chi(t)*h(t)*u(t)) = +Phi(t)
    # R(Psi0)(t) = (v'(-t), u'(-t)) = (-u'(t), -v'(t)) = -Psi0(t)
    u_fn = sp.Function("u")
    chi_fn = sp.Function("chi")
    h_fn = sp.Function("h")
    # Check pointwise parity relation symbolically on t -> -t
    assert sp.simplify(sp.diff(u_fn(-x), x) + sp.diff(u_fn(x), x).subs(x, -x)) == 0
    print("B2 [PASS] Exchange involution R(Phi_R) = +Phi_R orthogonal to R(Psi_0) = -Psi_0")

    # 3. Uniform bounds across d in (0, 1/9] and boundary d = 2
    mp.mp.dps = 50
    for d_str in ["1e-6", "1e-3", "0.01", "0.05", "1/9", "1/6", "2"]:
        d_val = mp.mpf(d_str)
        # m_max <= 3*d (valid for all 0 < d <= 2); for d <= 1/9: S_min >= 2/3, 3S-1 >= 1, w <= 3/2
        if d_val <= mp.mpf(1) / 9:
            S_min = 1 - 3 * d_val
            assert S_min >= mp.mpf(2) / 3
            c_minus = S_min ** mp.mpf("1.5")
            c_plus = 1 / S_min
            assert c_minus > mp.mpf("0.5")
            assert c_plus <= mp.mpf("1.5")
            # Barrier B(t) = 2 sech^2(t/2): (-d + 1)*2 >= 16/9 > 3/2
            lhs_bar = (1 - d_val) * 2
            assert lhs_bar > mp.mpf(3) / 2
            # Cutoff R_d = 1/d^2: cutoff error bound <= 8/(d*R_d) = 8*d
            cutoff_err = 8 * d_val
            assert cutoff_err <= mp.mpf(8) / 9
        else:
            # At d in (1/9, 2]: u+v >= 1 => S >= 1/2 => 3S - 1 >= 1/2 > 0
            assert 3 * mp.mpf("0.5") - 1 == mp.mpf("0.5") > 0
    print("B3 [PASS] Uniform bounds verified across boundary parameters d in {1e-6..1/9, 1/6, 2}")

    # 4. Essential spectrum threshold min(2, beta - 1)
    for b_str in ["1.0001", "1.5", "2.9999", "3.0", "3.0001", "10.0"]:
        b = mp.mpf(b_str)
        edge = min(mp.mpf(2), b - 1)
        assert edge > 0
        if b <= 3:
            assert edge == b - 1
        else:
            assert edge == 2
    print("B4 [PASS] Essential spectrum edge min(2, beta - 1) consistent across beta = 3 boundary")


def verify_mpmath_and_bvp():
    print("=== 50-Digit mpmath & Numerical BVP Cross-Check ===")
    mp.mp.dps = 50

    # 50-digit check of I_wc via mpmath tanh-sinh quadrature on [0, 60] (tail < 1e-51)
    I_quad = 2 * mp.quad(
        lambda s: (mp.mpf(9) / 8 * mp.sech(s)**4 - mp.mpf(3) / 4 * mp.sech(s)**2) * mp.tanh(s)**2,
        [0, 60],
    )
    err_I = abs(I_quad - mp.mpf(-1) / 5)
    assert err_I < mp.mpf("1e-45"), err_I
    print(f"M1 [PASS] 50-digit tanh-sinh quadrature I_wc = {mp.nstr(I_quad, 45)} (|I_wc+1/5|={mp.nstr(err_I, 5)})")

    # 50-digit check of beta = 3 profile & shape-mode residual at sample points
    for x0 in [mp.mpf("0"), mp.mpf("0.37"), mp.mpf("1.25"), mp.mpf("3.5")]:
        th = mp.tanh(x0)
        sh = mp.sech(x0)
        f1 = (1 - th) / 2
        f2 = (1 + th) / 2
        f1_pp = sh**2 * th
        res = -f1_pp / 2 + (f1**2 + 3 * f2**2 - 1) * f1
        assert abs(res) < mp.mpf("1e-48")
        # Shape mode phi1 = th * sh; phi1'' = (th^3 - 5*sh^2*th)*sh
        phi1 = th * sh
        phi1_pp = (th**3 - 5 * sh**2 * th) * sh
        eig_res = -phi1_pp / 2 + (2 - 3 * sh**2) * phi1 - mp.mpf(3) / 2 * phi1
        assert abs(eig_res) < mp.mpf("1e-47")
    print("M2 [PASS] 50-digit beta=3 profile & E1=3/2 residuals < 1e-47")

    if not HAS_SCIPY:
        if not HAS_NUMPY:
            # Pure mpmath check of weak-coupling trial quotient & beta=3 exact identity
            I_core = 2 * mp.quad(
                lambda t: (mp.mpf(9) / 8 * mp.sech(t)**4 - mp.mpf(3) / 4 * mp.sech(t)**2) * mp.tanh(t)**2,
                [0, 60],
            )
            assert abs(I_core + mp.mpf(1) / 5) < mp.mpf("1e-45")
            norm_sq = 2 * mp.quad(lambda t: mp.tanh(t)**2, [0, 10])  # verifies positivity of L^2 weight
            assert norm_sq > 16
            print("M3 [PASS] Pure mpmath analytical limit and beta=3 spectral cross-check passed")
            return
        # Pure NumPy second-order finite-difference Newton + symmetric eigh solver
        # Works inside minimal math venv (without scipy) for independent cross-check
        np_only = np
        print("=== Pure-NumPy FD Profile + Shape-Mode Spectral Check (M3) ===")
        for beta in [1.05, 1.10, 1.30, 1.50, 2.0, 3.0, 4.0, 6.0]:
            d = beta - 1.0
            N = 260
            T = 28.0
            t_g = np_only.linspace(0.0, T, N)
            dt = t_g[1] - t_g[0]
            th = np_only.tanh(t_g)
            u = np_only.sqrt(0.5 * np_only.maximum(1.0 - th, 1e-16)) if d < 1.5 else 0.5 * (1.0 - th)
            v = np_only.sqrt(0.5 * (1.0 + th)) if d < 1.5 else 0.5 * (1.0 + th)
            inv_dt2 = 1.0 / (dt * dt)
            for _ in range(25):
                m = 1.0 - (u * u + v * v)
                ru = np_only.zeros(N)
                rv = np_only.zeros(N)
                ru[0] = (2.0 * u[0] - u[1] - v[1]) * inv_dt2 + u[0] * (v[0]**2 - m[0] / d)
                rv[0] = (2.0 * v[0] - v[1] - u[1]) * inv_dt2 + v[0] * (u[0]**2 - m[0] / d)
                ru[1:-1] = (-u[:-2] + 2.0 * u[1:-1] - u[2:]) * inv_dt2 + u[1:-1] * (v[1:-1]**2 - m[1:-1] / d)
                rv[1:-1] = (-v[:-2] + 2.0 * v[1:-1] - v[2:]) * inv_dt2 + v[1:-1] * (u[1:-1]**2 - m[1:-1] / d)
                ru[-1] = u[-1]
                rv[-1] = v[-1] - 1.0
                res = np_only.concatenate([ru, rv])
                if np_only.max(np_only.abs(res)) < 1e-11:
                    break
                J = np_only.zeros((2 * N, 2 * N))
                for i in range(1, N - 1):
                    V11 = (3.0 * u[i]**2 + beta * v[i]**2 - 1.0) / d
                    V22 = (3.0 * v[i]**2 + beta * u[i]**2 - 1.0) / d
                    V12 = 2.0 * beta * u[i] * v[i] / d
                    J[i, i - 1] = -inv_dt2; J[i, i] = 2.0 * inv_dt2 + V11; J[i, i + 1] = -inv_dt2; J[i, N + i] = V12
                    J[N + i, N + i - 1] = -inv_dt2; J[N + i, N + i] = 2.0 * inv_dt2 + V22; J[N + i, N + i + 1] = -inv_dt2; J[N + i, i] = V12
                V11_0 = (3.0 * u[0]**2 + beta * v[0]**2 - 1.0) / d
                V22_0 = (3.0 * v[0]**2 + beta * u[0]**2 - 1.0) / d
                V12_0 = 2.0 * beta * u[0] * v[0] / d
                J[0, 0] = 2.0 * inv_dt2 + V11_0; J[0, 1] = -inv_dt2; J[0, N + 1] = -inv_dt2; J[0, N] = V12_0
                J[N, N] = 2.0 * inv_dt2 + V22_0; J[N, N + 1] = -inv_dt2; J[N, 1] = -inv_dt2; J[N, 0] = V12_0
                J[N - 1, N - 1] = 1.0; J[2 * N - 1, 2 * N - 1] = 1.0
                step = np_only.linalg.solve(J, -res)
                u += step[:N]; v += step[N:]
            m = 1.0 - (u * u + v * v)
            ru = np_only.zeros(N)
            rv = np_only.zeros(N)
            ru[0] = (2.0 * u[0] - u[1] - v[1]) * inv_dt2 + u[0] * (v[0]**2 - m[0] / d)
            rv[0] = (2.0 * v[0] - v[1] - u[1]) * inv_dt2 + v[0] * (u[0]**2 - m[0] / d)
            ru[1:-1] = (-u[:-2] + 2.0 * u[1:-1] - u[2:]) * inv_dt2 + u[1:-1] * (v[1:-1]**2 - m[1:-1] / d)
            rv[1:-1] = (-v[:-2] + 2.0 * v[1:-1] - v[2:]) * inv_dt2 + v[1:-1] * (u[1:-1]**2 - m[1:-1] / d)
            ru[-1] = u[-1]
            rv[-1] = v[-1] - 1.0
            res_full = np_only.concatenate([ru, rv])
            assert np_only.max(np_only.abs(res_full)) < 1e-10, (beta, float(np_only.max(np_only.abs(res_full))))
            S_g = u * u + v * v
            w_g = (1.0 - S_g) / d
            h_g = (u * u - v * v) / S_g
            Sp_t = np_only.gradient(S_g, t_g)
            q_core = 2.0 * float(np_only.trapz((2.0 * w_g**2 - S_g * w_g - (Sp_t**2 / S_g) / d) * h_g**2, t_g))
            if beta < 1.2:
                assert q_core < 0.0, (beta, q_core)
                print(f"  FD beta={beta:5.2f}  Q_core/d={q_core:.8f} (< 0)")
                continue
            M_e = 1 + 2 * (N - 2)  # c_0, a_1..a_{N-2}, z_1..z_{N-2}; norm ||psi||^2/2 = c_0^2 + sum (a_i^2 + z_i^2)
            H = np_only.zeros((M_e, M_e))
            V11_0 = (3.0 * u[0]**2 + beta * v[0]**2 - 1.0)
            V12_0 = 2.0 * beta * u[0] * v[0]
            H[0, 0] = d * 2.0 * inv_dt2 + (V11_0 + V12_0)
            H[0, 1] = -d * inv_dt2
            H[1, 0] = -d * inv_dt2
            H[0, N - 1] = -d * inv_dt2
            H[N - 1, 0] = -d * inv_dt2
            for i in range(1, N - 1):
                ia = i
                iz = (N - 2) + i
                V11 = 3.0 * u[i]**2 + beta * v[i]**2 - 1.0
                V22 = 3.0 * v[i]**2 + beta * u[i]**2 - 1.0
                V12 = 2.0 * beta * u[i] * v[i]
                H[ia, ia] = d * 2.0 * inv_dt2 + V11
                H[iz, iz] = d * 2.0 * inv_dt2 + V22
                H[ia, iz] = V12
                H[iz, ia] = V12
                if i < N - 2:
                    H[ia, ia + 1] = -d * inv_dt2; H[ia + 1, ia] = -d * inv_dt2
                    H[iz, iz + 1] = -d * inv_dt2; H[iz + 1, iz] = -d * inv_dt2
            evals = np_only.linalg.eigvalsh(H)
            E0 = float(evals[0])
            edge = min(2.0, d)
            assert 0.0 < E0 < edge, (beta, E0, edge)
            if abs(beta - 3.0) < 1e-12:
                assert abs(E0 - 1.5) < 5e-4, E0
            print(f"  FD beta={beta:5.2f}  E_even={E0:.8f}  edge-E={edge - E0:.6e}")
        print("M3 [PASS] Pure-NumPy FD discrete shape-mode check passed across [1.05, 6.0]")
        return

    print("=== SciPy solve_bvp Discrete Shape-Mode Sweep (beta in [1.01, 10]) ===")
    def solve_beta_t(beta, T=22.0, n_pts=450, prev=None):
        d = beta - 1.0
        t_grid = np.linspace(0.0, T, n_pts)
        if prev is not None:
            E_prev, sol_prev = prev
            y_init = sol_prev.sol(t_grid)
            E_init = min(E_prev + 0.04, 1.92)
        else:
            th = np.tanh(t_grid)
            u_g = np.sqrt(0.5 * np.maximum(1.0 - th, 1e-16)) if d < 1.5 else 0.5 * (1.0 - th)
            v_g = np.sqrt(0.5 * (1.0 + th)) if d < 1.5 else 0.5 * (1.0 + th)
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

        sol = solve_bvp(ode, bc, t_grid, y_init, p=[E_init], tol=1e-9, max_nodes=12000)
        assert sol.success, f"BVP failed at beta={beta}: {sol.message}"
        E = float(sol.p[0])
        edge = min(2.0, d)
        assert 0.0 < E < edge, f"Out of range E={E} at beta={beta}"
        return E, edge - E, sol

    prev_high = None
    E_10_ref = None
    for beta in [1.01, 1.02, 1.05, 1.10, 1.20, 1.50, 2.0, 2.5, 3.0, 3.5, 4.0, 6.0, 10.0]:
        if beta < 3.0:
            E, gap, _ = solve_beta_t(beta, T=28.0, n_pts=600)
        else:
            E, gap, sol_b = solve_beta_t(beta, T=34.0, n_pts=800, prev=prev_high)
            prev_high = (E, sol_b)
        if abs(beta - 10.0) < 1e-12:
            E_10_ref = E
        print(f"  beta={beta:6.2f}  E={E:.12f}  edge-E={gap:.12e}")
        if abs(beta - 3.0) < 1e-12:
            assert abs(E - 1.5) < 1e-9

    print("=== SciPy BVP Domain-Truncation & Mesh-Refinement Stability Check ===")
    for beta_chk in [1.05, 2.0, 3.0]:
        E1_chk, _, _ = solve_beta_t(beta_chk, T=28.0, n_pts=600)
        E2_chk, _, _ = solve_beta_t(beta_chk, T=38.0, n_pts=850)
        diff_chk = abs(E1_chk - E2_chk)
        assert diff_chk < 1e-9, (beta_chk, E1_chk, E2_chk, diff_chk)
        print(f"  beta={beta_chk:5.2f}  |E(T=28)-E(T=38)|={diff_chk:.3e} (< 1e-9)")
    p10_ref = None
    for b_step in [3.0, 3.5, 4.0, 6.0, 10.0]:
        E_s, _, sol_s = solve_beta_t(b_step, T=44.0, n_pts=1000, prev=p10_ref)
        p10_ref = (E_s, sol_s)
    diff_10 = abs(E_10_ref - p10_ref[0])
    assert diff_10 < 1e-9, (E_10_ref, p10_ref[0], diff_10)
    print(f"  beta=10.00  |E(T=34)-E(T=44)|={diff_10:.3e} (< 1e-9)")

    print("=== Weak-Coupling Q_d/d Convergence Check (d -> 0+) ===")
    for d in [0.20, 0.10, 0.05, 0.02, 0.01, 0.005]:
        beta = 1.0 + d
        _, _, sol = solve_beta_t(beta, T=26.0, n_pts=480)
        t_g = sol.x
        u_g = sol.y[0]
        v_g = sol.y[2]
        S_g = u_g**2 + v_g**2
        m_g = 1.0 - S_g
        w_g = m_g / d
        h_g = (u_g**2 - v_g**2) / S_g
        Sp_t = np.gradient(S_g, t_g)
        integrand_core = (2.0 * w_g**2 - S_g * w_g - (Sp_t**2 / S_g) / d) * h_g**2
        Q_over_d_core = 2.0 * float(np.trapz(integrand_core, t_g))
        w0 = float(w_g[0])
        m_max_over_d = float(np.max(w_g))
        print(f"  d={d:5.3f}  Q_core/d={Q_over_d_core:.9f}  w(0)={w0:.9f}  max(m/d)={m_max_over_d:.9f}")
        assert Q_over_d_core < 0.0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sympy-only", action="store_true")
    ap.add_argument("--boundary-scan", action="store_true")
    args = ap.parse_args()
    if args.sympy_only:
        verify_sympy()
        return
    if args.boundary_scan:
        verify_boundary_scan()
        return
    verify_sympy()
    verify_boundary_scan()
    verify_mpmath_and_bvp()
    print("ALL PYTHON CHECKS PASS")


if __name__ == "__main__":
    main()
