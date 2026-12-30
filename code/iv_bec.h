#ifndef IV_BEC_H
#define IV_BEC_H

/*
 * Zero-libm IEEE-754 binary64 directed-rounding interval arithmetic.
 * Uses SSE MXCSR upward rounding mode (FE_UPWARD equivalent, bits 14:13 = 10)
 * without calling libm or hardware sqrt instructions.
 */

#include <stdint.h>

typedef struct {
    double lo;
    double hi;
} iv_t;

static inline unsigned int mxcsr_read(void) {
    unsigned int csr = 0;
    __asm__ __volatile__("stmxcsr %0" : "=m"(csr));
    return csr;
}

static inline void mxcsr_write(unsigned int csr) {
    __asm__ __volatile__("ldmxcsr %0" : : "m"(csr));
}

static inline unsigned int mxcsr_set_upward(void) {
    unsigned int old_csr = mxcsr_read();
    unsigned int new_csr = (old_csr & ~0x6000u) | 0x4000u; /* RC = +inf */
    mxcsr_write(new_csr);
    return old_csr;
}

/* Prevent compiler constant folding / CSE across rounding mode changes. */
static inline double barrier_d(double x) {
    __asm__ __volatile__("" : "+x"(x));
    return x;
}

static inline double up_add(double a, double b) {
    return barrier_d(barrier_d(a) + barrier_d(b));
}

static inline double up_sub(double a, double b) {
    return barrier_d(barrier_d(a) - barrier_d(b));
}

static inline double up_mul(double a, double b) {
    return barrier_d(barrier_d(a) * barrier_d(b));
}

static inline double up_div(double a, double b) {
    return barrier_d(barrier_d(a) / barrier_d(b));
}

static inline double dn_add(double a, double b) {
    return -up_add(-a, -b);
}

static inline double dn_sub(double a, double b) {
    return -up_sub(-a, -b);
}

static inline double dn_mul(double a, double b) {
    return -up_mul(-a, b);
}

static inline double dn_div(double a, double b) {
    return -up_div(-a, b);
}

static inline iv_t iv_pt(double x) {
    iv_t r = {x, x};
    return r;
}

static inline iv_t iv_make(double lo, double hi) {
    iv_t r = {lo, hi};
    return r;
}

static inline iv_t iv_neg(iv_t a) {
    iv_t r = {-a.hi, -a.lo};
    return r;
}

static inline iv_t iv_add(iv_t a, iv_t b) {
    iv_t r = {dn_add(a.lo, b.lo), up_add(a.hi, b.hi)};
    return r;
}

static inline iv_t iv_sub(iv_t a, iv_t b) {
    iv_t r = {dn_sub(a.lo, b.hi), up_sub(a.hi, b.lo)};
    return r;
}

static inline iv_t iv_mul(iv_t a, iv_t b) {
    double p1_hi = up_mul(a.lo, b.lo);
    double p2_hi = up_mul(a.lo, b.hi);
    double p3_hi = up_mul(a.hi, b.lo);
    double p4_hi = up_mul(a.hi, b.hi);
    double p1_lo = dn_mul(a.lo, b.lo);
    double p2_lo = dn_mul(a.lo, b.hi);
    double p3_lo = dn_mul(a.hi, b.lo);
    double p4_lo = dn_mul(a.hi, b.hi);
    double lo = p1_lo;
    if (p2_lo < lo) lo = p2_lo;
    if (p3_lo < lo) lo = p3_lo;
    if (p4_lo < lo) lo = p4_lo;
    double hi = p1_hi;
    if (p2_hi > hi) hi = p2_hi;
    if (p3_hi > hi) hi = p3_hi;
    if (p4_hi > hi) hi = p4_hi;
    return iv_make(lo, hi);
}

static inline iv_t iv_sq(iv_t a) {
    if (a.lo >= 0.0) {
        return iv_make(dn_mul(a.lo, a.lo), up_mul(a.hi, a.hi));
    }
    if (a.hi <= 0.0) {
        return iv_make(dn_mul(a.hi, a.hi), up_mul(a.lo, a.lo));
    }
    double h1 = up_mul(a.lo, a.lo);
    double h2 = up_mul(a.hi, a.hi);
    return iv_make(0.0, (h1 > h2) ? h1 : h2);
}

static inline iv_t iv_div(iv_t a, iv_t b) {
    /* Requires 0 not in [b.lo, b.hi]. */
    double r_lo = dn_div(1.0, b.hi);
    double r_hi = up_div(1.0, b.lo);
    return iv_mul(a, iv_make(r_lo, r_hi));
}

/* Software binary64 interval square root without hwsqrt or libm. */
static inline iv_t iv_sqrt_pos(iv_t a) {
    if (a.lo <= 0.0) {
        /* Safe fallback for intervals touching 0: [0, sqrt_hi(a.hi)] */
        double hi = (a.hi <= 0.0) ? 0.0 : ((a.hi > 1.0) ? a.hi : 1.0);
        if (a.hi > 0.0) {
            double lo_b = 0.0;
            for (int i = 0; i < 60; i++) {
                double mid = 0.5 * (lo_b + hi);
                if (dn_mul(mid, mid) >= a.hi) hi = mid; else lo_b = mid;
            }
        }
        return iv_make(0.0, hi);
    }
    double lo = (a.lo < 1.0) ? a.lo : 1.0;
    double hi = (a.lo > 1.0) ? a.lo : 1.0;
    for (int i = 0; i < 60; i++) {
        double mid = 0.5 * (lo + hi);
        if (up_mul(mid, mid) <= a.lo) lo = mid; else hi = mid;
    }
    double lo_out = lo;

    lo = (a.hi < 1.0) ? a.hi : 1.0;
    hi = (a.hi > 1.0) ? a.hi : 1.0;
    for (int i = 0; i < 60; i++) {
        double mid = 0.5 * (lo + hi);
        if (dn_mul(mid, mid) >= a.hi) hi = mid; else lo = mid;
    }
    double hi_out = hi;
    return iv_make(lo_out, hi_out);
}

#endif
