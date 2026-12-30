/*
 * Zero-libm C99 directed-rounding interval certifier for:
 * 1D Two-Component BEC Domain Wall (beta = 3 exact spectrum & beta -> 1+ shape mode).
 *
 * All floating-point arithmetic executes under SSE MXCSR RC = +inf (upward),
 * using downward negation tricks for lower bounds, zero FMA, zero hwsqrt,
 * zero x87, and zero libm. Floating-point outputs use %a hex literals (MT-423/MT-432).
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "iv_bec.h"

typedef struct {
    int flip_iwc_coeff;     /* Mutant 1: replace 9/8 by 15/8 in I_wc integrand */
    int bad_beta3_eval;     /* Mutant 2: replace 3/2 by 5/4 in beta=3 shape-mode eigenvalue */
    int bad_barrier_const;  /* Mutant 3: replace C0=2 by C0=1 in uniform w_d barrier */
    int bad_cutoff_scale;   /* Mutant 4: replace R_d=1/d^2 by R_d=1 in cutoff bound */
} cfg_t;

static iv_t iv_rat(double num, double den) {
    return iv_div(iv_pt(num), iv_pt(den));
}

static int iv_contains_zero(iv_t x) {
    return (x.lo <= 0.0 && 0.0 <= x.hi);
}

/* Certify I_wc = int_{-1}^{1} ((c98)*(1 - y^2) - 3/4) y^2 dy via N=1024 interval Riemann boxes. */
static int cert_iwc(const cfg_t *cfg, iv_t *out_I) {
    const int N = 1024;
    iv_t c98 = cfg->flip_iwc_coeff ? iv_rat(15.0, 8.0) : iv_rat(9.0, 8.0);
    iv_t c34 = iv_rat(3.0, 4.0);
    iv_t sum = iv_pt(0.0);
    iv_t h = iv_rat(2.0, (double)N);

    for (int k = 0; k < N; k++) {
        double a = dn_add(-1.0, dn_mul((double)k, h.lo));
        double b = up_add(-1.0, up_mul((double)(k + 1), h.hi));
        if (k == 0) a = -1.0;
        if (k == N - 1) b = 1.0;
        iv_t y = iv_make(a, b);
        iv_t y2 = iv_sq(y);
        iv_t one_m_y2 = iv_sub(iv_pt(1.0), y2);
        iv_t val = iv_mul(iv_sub(iv_mul(c98, one_m_y2), c34), y2);
        sum = iv_add(sum, iv_mul(val, h));
    }
    *out_I = sum;

    /* Must be strictly negative and enclose -1/5 when unsabotaged. */
    if (!(sum.hi < -0.19)) return 1;
    iv_t exact_m15 = iv_rat(-1.0, 5.0);
    if (sum.lo > exact_m15.hi || sum.hi < exact_m15.lo) return 2;
    return 0;
}

/* Certify beta=3 algebraic profile, SUSY factorization, and eigenmodes across t = tanh(x) in [-1, 1]. */
static int cert_beta3_modes(const cfg_t *cfg, double *max_abs_res) {
    const int N = 256;
    iv_t half = iv_rat(1.0, 2.0);
    iv_t three = iv_pt(3.0);
    iv_t e1_claim = cfg->bad_beta3_eval ? iv_rat(5.0, 4.0) : iv_rat(3.0, 2.0);
    double worst = 0.0;

    for (int k = 0; k < N; k++) {
        double a = dn_add(-1.0, dn_mul((double)k, dn_div(2.0, (double)N)));
        double b = up_add(-1.0, up_mul((double)(k + 1), up_div(2.0, (double)N)));
        if (k == 0) a = -1.0;
        if (k == N - 1) b = 1.0;
        iv_t t = iv_make(a, b);
        iv_t t2 = iv_sq(t);
        iv_t s = iv_sub(iv_pt(1.0), t2); /* s = sech^2(x) = 1 - t^2 */

        /* 1. Profile ODE residual: -1/2 f1'' + (f1^2 + 3 f2^2 - 1) f1 = 0 */
        iv_t f1 = iv_mul(iv_sub(iv_pt(1.0), t), half);
        iv_t f2 = iv_mul(iv_add(iv_pt(1.0), t), half);
        iv_t f1_pp = iv_mul(s, t);
        iv_t r1 = iv_add(iv_neg(iv_mul(half, f1_pp)),
                         iv_mul(iv_sub(iv_add(iv_sq(f1), iv_mul(three, iv_sq(f2))), iv_pt(1.0)), f1));
        if (!iv_contains_zero(r1)) return 10;

        /* 2. Decoupling: V_diag + V_off = 2, V_diag - V_off = 2 - 3s */
        iv_t Vdiag = iv_sub(iv_add(iv_mul(three, iv_sq(f1)), iv_mul(three, iv_sq(f2))), iv_pt(1.0));
        iv_t Voff = iv_mul(iv_pt(6.0), iv_mul(f1, f2));
        if (!iv_contains_zero(iv_sub(iv_add(Vdiag, Voff), iv_pt(2.0)))) return 11;
        iv_t pot_diff = iv_sub(iv_pt(2.0), iv_mul(three, s));
        if (!iv_contains_zero(iv_sub(iv_sub(Vdiag, Voff), pot_diff))) return 12;

        /* 3. Translation zero mode phi0 = s: -1/2 phi0'' + (2 - 3s) phi0 = 0 */
        iv_t phi0_pp = iv_mul(iv_mul(iv_pt(2.0), s), iv_sub(iv_mul(iv_pt(2.0), t2), s));
        iv_t r_phi0 = iv_add(iv_neg(iv_mul(half, phi0_pp)), iv_mul(pot_diff, s));
        if (!iv_contains_zero(r_phi0)) return 13;

        /* 4. Shape mode factor (dividing out sig = sech(x) > 0):
         * -1/2 (t^3 - 5 s t) + (2 - 3s) t - E1 * t = 0
         */
        iv_t t3 = iv_mul(t2, t);
        iv_t phi1_pp_fac = iv_sub(t3, iv_mul(iv_pt(5.0), iv_mul(s, t)));
        iv_t r_phi1 = iv_sub(iv_add(iv_neg(iv_mul(half, phi1_pp_fac)), iv_mul(pot_diff, t)),
                             iv_mul(e1_claim, t));
        if (!iv_contains_zero(r_phi1)) return 14;

        /* 5. Threshold resonance phi_r = 2 - 3s: -1/2 phi_r'' + (2 - 3s) phi_r - 2 phi_r = 0 */
        iv_t phir_pp = iv_mul(iv_pt(6.0), iv_mul(s, iv_sub(s, iv_mul(iv_pt(2.0), t2))));
        iv_t r_phir = iv_sub(iv_add(iv_neg(iv_mul(half, phir_pp)), iv_mul(pot_diff, pot_diff)),
                             iv_mul(iv_pt(2.0), pot_diff));
        if (!iv_contains_zero(r_phir)) return 15;

        double rad = (-r_phi1.lo > r_phi1.hi) ? -r_phi1.lo : r_phi1.hi;
        if (rad > worst) worst = rad;
    }
    *max_abs_res = worst;
    return 0;
}

/* Certify uniform weak-coupling constants for d in (0, 1/80] and (0, 1/9]. */
static int cert_weak_coupling_bounds(const cfg_t *cfg, iv_t *out_smin, iv_t *out_cminus, iv_t *out_cut) {
    iv_t d_max = iv_rat(1.0, 9.0);
    iv_t smin = iv_sub(iv_pt(1.0), iv_mul(iv_pt(3.0), d_max)); /* >= 2/3 */
    if (!(smin.lo >= 0.66)) return 20;

    iv_t three_s_m1 = iv_sub(iv_mul(iv_pt(3.0), smin), iv_pt(1.0));
    if (!(three_s_m1.lo >= 0.999)) return 21;

    iv_t smin_sqrt = iv_sqrt_pos(smin);
    iv_t cminus = iv_mul(smin, smin_sqrt); /* S_min^(3/2) */
    if (!(cminus.lo > 0.5)) return 22;

    /* Barrier dominance: (-d + (3 S_min - 1)) * C0 > 3/2 on d in (0, 1/9] */
    iv_t C0 = cfg->bad_barrier_const ? iv_pt(1.0) : iv_pt(2.0);
    iv_t bar_lhs = iv_mul(iv_sub(three_s_m1, d_max), C0);
    iv_t bar_rhs = iv_rat(3.0, 2.0);
    if (!(bar_lhs.lo > bar_rhs.hi)) return 23;

    /* Cutoff error at d_cut = 1/100 with R_d = 1/d^2 (or broken R_d = 1): 8 / (d * R_d) <= 0.1 */
    iv_t d_cut = iv_rat(1.0, 100.0);
    iv_t R_d = cfg->bad_cutoff_scale ? iv_pt(1.0) : iv_div(iv_pt(1.0), iv_sq(d_cut));
    iv_t cut_err = iv_div(iv_pt(8.0), iv_mul(d_cut, R_d));
    if (!(cut_err.hi <= 0.1)) return 24;

    *out_smin = smin;
    *out_cminus = cminus;
    *out_cut = cut_err;
    return 0;
}

static int run_once(const cfg_t *cfg, int quiet) {
    unsigned int saved_csr = mxcsr_set_upward();
    iv_t I_wc = iv_pt(0.0);
    double max_res = 0.0;
    iv_t smin = iv_pt(0.0), cminus = iv_pt(0.0), cut_err = iv_pt(0.0);

    int rc1 = cert_iwc(cfg, &I_wc);
    int rc2 = cert_beta3_modes(cfg, &max_res);
    int rc3 = cert_weak_coupling_bounds(cfg, &smin, &cminus, &cut_err);

    mxcsr_write(saved_csr);

    if (!quiet) {
        printf("I_wc_interval = [%a, %a]\n", I_wc.lo, I_wc.hi);
        printf("beta3_max_abs_res = %a\n", max_res);
        printf("weak_S_min = [%a, %a]\n", smin.lo, smin.hi);
        printf("weak_c_minus = [%a, %a]\n", cminus.lo, cminus.hi);
        printf("weak_cutoff_err_d1_100 = [%a, %a]\n", cut_err.lo, cut_err.hi);
        printf("I_wc_dec = [%.17g, %.17g]\n", I_wc.lo, I_wc.hi);
    }

    if (rc1 != 0) return rc1;
    if (rc2 != 0) return rc2;
    if (rc3 != 0) return rc3;

    /* Outward strtod read-back verification (MT-423) */
    char buf[128];
    snprintf(buf, sizeof(buf), "%a %a", I_wc.lo, I_wc.hi);
    char *endp = NULL;
    double rb_lo = strtod(buf, &endp);
    double rb_hi = strtod(endp, NULL);
    if (rb_lo != I_wc.lo || rb_hi != I_wc.hi) return 30;
    return 0;
}

static int run_self_test(void) {
    cfg_t clean = {0, 0, 0, 0};
    int rc_control = run_once(&clean, 0);
    if (rc_control != 0) {
        printf("CONTROL FAIL rc=%d\n", rc_control);
        return 1;
    }
    printf("CONTROL PASS rc=0\n");

    const char *names[4] = {
        "mutant1_flip_iwc_coeff",
        "mutant2_bad_beta3_eval",
        "mutant3_bad_barrier_const",
        "mutant4_bad_cutoff_scale"
    };
    for (int m = 0; m < 4; m++) {
        cfg_t mut = {0, 0, 0, 0};
        if (m == 0) mut.flip_iwc_coeff = 1;
        if (m == 1) mut.bad_beta3_eval = 1;
        if (m == 2) mut.bad_barrier_const = 1;
        if (m == 3) mut.bad_cutoff_scale = 1;
        int rc_mut = run_once(&mut, 1);
        if (rc_mut == 0) {
            printf("SABOTAGE FAIL: %s unexpectedly passed!\n", names[m]);
            return 2;
        }
        printf("SABOTAGE REJECTED PASS: %s rc=%d\n", names[m], rc_mut);
    }
    printf("ALL 4 SABOTAGE MUTANTS REJECTED + CONTROL PASSED\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    if (argc >= 2 && strcmp(argv[1], "--sabotage") == 0) {
        return run_self_test();
    }
    cfg_t clean = {0, 0, 0, 0};
    int rc = run_once(&clean, 0);
    printf("CERT STATUS: %s (rc=%d)\n", rc == 0 ? "PASS" : "FAIL", rc);
    return rc;
}
