#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}
static inline double rand01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static inline int bitlen(int k) {
    int m = 0;
    while (k > 0) { m++; k >>= 1; }
    return m;
}

/* Strategy 0: dyadic telescoping c_0 = 1/2, c_k = 1 / (2^{m-1} * m * (m+1)) for k >= 1 */
static double c_dyadic(int k) {
    if (k == 0) return 0.5;
    int m = bitlen(k);
    double pow2 = (double)(1ULL << (m - 1));
    return 1.0 / (pow2 * (double)m * (double)(m + 1));
}
static double a_dyadic(int i) {
    if (i == 0) return 0.5;
    double cm1 = c_dyadic(i - 1);
    double ci = c_dyadic(i);
    return ci / (cm1 + ci);
}

/* Strategy 1: constant drift a_i = 0.35 */
static double a_const(int i) {
    return (i == 0) ? 0.5 : 0.35;
}

/* Strategy 2: paper Def 3 with c = 0.35 (eps = 0.1) */
static double a_paper(int i) {
    return (i == 0) ? 0.5 : (0.5 - 0.35 / (double)i);
}

typedef double (*strat_fn)(int);

static inline int step_agent(int x, strat_fn af) {
    if (x == 0) return (xorshift64() & 1ULL) ? 1 : -1;
    double a = af(x > 0 ? x : -x);
    int away = (rand01() < a) ? 1 : -1;
    return x + (x > 0 ? away : -away);
}

static double run_mc(strat_fn af, int d, int trials, uint64_t max_steps) {
    double sum = 0.0;
    int target = 2 * d;
    int timeouts = 0;
    for (int t = 0; t < trials; t++) {
        int x = 0, y = 0;
        uint64_t s = 0;
        while (x - y != target && s < max_steps) {
            x = step_agent(x, af);
            y = step_agent(y, af);
            s++;
        }
        if (s == max_steps) timeouts++;
        sum += (double)s;
    }
    if (timeouts > 0) {
        fprintf(stderr, "WARNING: d=%d had %d timeouts!\n", d, timeouts);
    }
    return sum / (double)trials;
}

static void check_strategy(const char *name, strat_fn af, int max_m, int trials) {
    printf("=== Strategy: %s ===\n", name);
    int max_k = (1 << (max_m + 1)) + 10;
    double *tc = malloc((size_t)(max_k + 1) * sizeof(double));
    double *tpi = malloc((size_t)(max_k + 1) * sizeof(double));
    tc[0] = 1.0;
    tpi[0] = 1.0;
    for (int i = 1; i <= max_k; i++) {
        double a = af(i);
        tpi[i] = tc[i - 1] / (1.0 - a);
        tc[i] = tpi[i] * a;
    }
    double sum_tc = 0.0;
    for (int k = 1; k <= max_k; k++) sum_tc += tc[k];
    double e1 = run_mc(af, 1, trials, 10000000ULL);
    printf("E[T_1] (MC) = %.4f,  0.5*(sum_{k>=1} tc_k) + 1.75 = %.4f  (bound: E[T_1] >= %.4f)\n",
           e1, 0.5 * sum_tc + 1.75, 0.5 * sum_tc + 1.75);

    double dyadic_lhs = 0.0;
    double S0 = 0.5 + 0.5 * sum_tc;
    for (int m = 1; m <= max_m; m++) {
        int d = 1 << m;
        int tr = (d <= 8) ? trials : ((d <= 32) ? trials / 5 : trials / 20);
        if (tr < 2000) tr = 2000;
        double ed = run_mc(af, d, tr, 50000000ULL);
        double lb = 0.5;
        for (int k = 1; k < d; k++) lb += 1.0 / tc[k];
        /* Path resistance UB: 2 c_G * R_path <= (8 S0^2) * sum_{k=0}^{2d-2} (2 / c_k) = 16 S0^2 * sum 1/c_k,
           with c_k = tc[k]/2 so 1/c_k = 2/tc[k] (and c_0 = 1/2 so 1/c_0 = 2). */
        double sum_inv_c = 2.0;
        for (int k = 1; k <= 2 * d - 2; k++) sum_inv_c += 2.0 / tc[k];
        double ub = 16.0 * S0 * S0 * sum_inv_c;
        dyadic_lhs += ((double)d * (double)d) / ed;
        printf("  d=%3d: LB=%.2f <= E[T_d]=%.2f <= UB=%.2f  | E[T_d]/(d^2 (log2 d + 1)^2) = %.3f\n",
               d, lb, ed, ub, ed / ((double)d * (double)d * (double)(m + 1) * (double)(m + 1)));
    }
    printf("  Dyadic sum_{m=1..%d} (2^m)^2 / E[T_{2^m}] = %.4f <= 8*E[T_1]-14 = %.4f\n\n",
           max_m, dyadic_lhs, 8.0 * e1 - 14.0);
    free(tc);
    free(tpi);
}

int main(void) {
    check_strategy("Dyadic Telescoping c_k = 1/(2^{m-1} m(m+1))", a_dyadic, 5, 30000);
    check_strategy("Constant Drift a_i = 0.35", a_const, 3, 30000);
    check_strategy("Paper Def 3 (c = 0.35)", a_paper, 5, 20000);
    return 0;
}
