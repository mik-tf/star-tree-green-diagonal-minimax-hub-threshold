#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Zero-libm C99 exact rational certifier for W41-A3:
 * Unequal-arm k-star tree grounded Laplacian Green's diagonal minimax,
 * positive rooted-tree multipliers, weighted quadratic identity, and
 * hub-funding threshold M_0 = h * (k - 2)^2 / (k - 1) + k * (k - 3).
 *
 * Uses strictly ISO C99 checked int64_t rational arithmetic (no libm, no FMA).
 */

typedef struct {
    int64_t num;
    int64_t den;
} rat_t;

static int64_t abs64(int64_t x) {
    if (x == INT64_MIN) {
        fprintf(stderr, "overflow in abs64\n");
        exit(2);
    }
    return x < 0 ? -x : x;
}

static int64_t gcd64(int64_t a, int64_t b) {
    a = abs64(a);
    b = abs64(b);
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static int64_t mul64_chk(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > 0) {
        if (b > 0 && a > INT64_MAX / b) { fprintf(stderr, "mul overflow\n"); exit(2); }
        if (b < 0 && b < INT64_MIN / a) { fprintf(stderr, "mul overflow\n"); exit(2); }
    } else {
        if (b > 0 && a < INT64_MIN / b) { fprintf(stderr, "mul overflow\n"); exit(2); }
        if (b < 0 && a < INT64_MAX / b) { fprintf(stderr, "mul overflow\n"); exit(2); }
    }
    return a * b;
}

static int64_t add64_chk(int64_t a, int64_t b) {
    if (b > 0 && a > INT64_MAX - b) { fprintf(stderr, "add overflow\n"); exit(2); }
    if (b < 0 && a < INT64_MIN - b) { fprintf(stderr, "add overflow\n"); exit(2); }
    return a + b;
}

static rat_t rat_make(int64_t n, int64_t d) {
    rat_t r;
    int64_t g;
    if (d == 0) {
        fprintf(stderr, "division by zero in rat_make\n");
        exit(2);
    }
    if (d < 0) {
        n = -n;
        d = -d;
    }
    g = gcd64(n, d);
    r.num = n / g;
    r.den = d / g;
    return r;
}

static rat_t rat_add(rat_t a, rat_t b) {
    int64_t g = gcd64(a.den, b.den);
    int64_t bd = b.den / g;
    int64_t ad = a.den / g;
    int64_t n = add64_chk(mul64_chk(a.num, bd), mul64_chk(b.num, ad));
    int64_t d = mul64_chk(a.den, bd);
    return rat_make(n, d);
}

static rat_t rat_sub(rat_t a, rat_t b) {
    return rat_add(a, rat_make(-b.num, b.den));
}

static rat_t rat_mul(rat_t a, rat_t b) {
    int64_t g1 = gcd64(a.num, b.den);
    int64_t g2 = gcd64(b.num, a.den);
    int64_t n = mul64_chk(a.num / g1, b.num / g2);
    int64_t d = mul64_chk(a.den / g2, b.den / g1);
    return rat_make(n, d);
}

static rat_t rat_div(rat_t a, rat_t b) {
    if (b.num == 0) {
        fprintf(stderr, "division by zero in rat_div\n");
        exit(2);
    }
    return rat_mul(a, rat_make(b.den, b.num));
}

static rat_t rat_pow(rat_t a, int e) {
    rat_t res = rat_make(1, 1);
    int i;
    for (i = 0; i < e; i++) {
        res = rat_mul(res, a);
    }
    return res;
}

static int rat_eq(rat_t a, rat_t b) {
    return a.num == b.num && a.den == b.den;
}

static int rat_lt(rat_t a, rat_t b) {
    rat_t d = rat_sub(a, b);
    return d.num < 0;
}

static int rat_gt(rat_t a, rat_t b) {
    rat_t d = rat_sub(a, b);
    return d.num > 0;
}

#define MAX_V 32
#define MAX_K 8

typedef struct {
    const char *name;
    int k;
    int lengths[MAX_K];
} star_case_t;

typedef struct {
    int n;
    int deg_int[MAX_V];
    int vtype[MAX_V]; /* 0 = hub, 1 = inner, 2 = last */
    int adj[MAX_V][MAX_V];
    int dist[MAX_V][MAX_V];
} star_graph_t;

static void build_star(const star_case_t *sc, star_graph_t *g) {
    int i, j, arm, step, prev, cur, idx;
    int q[MAX_V], head, tail;
    g->n = 1;
    for (i = 0; i < sc->k; i++) {
        if (sc->lengths[i] < 2) {
            fprintf(stderr, "invalid arm length < 2\n");
            exit(2);
        }
        g->n += (sc->lengths[i] - 1);
    }
    if (g->n > MAX_V) {
        fprintf(stderr, "tree too large\n");
        exit(2);
    }
    memset(g->adj, 0, sizeof(g->adj));
    memset(g->deg_int, 0, sizeof(g->deg_int));
    g->vtype[0] = 0;
    idx = 1;
    for (arm = 0; arm < sc->k; arm++) {
        prev = 0;
        for (step = 1; step < sc->lengths[arm]; step++) {
            cur = idx++;
            g->adj[prev][cur] = 1;
            g->adj[cur][prev] = 1;
            g->deg_int[prev]++;
            g->deg_int[cur]++;
            g->vtype[cur] = (step < sc->lengths[arm] - 1) ? 1 : 2;
            prev = cur;
        }
    }
    for (i = 0; i < g->n; i++) {
        for (j = 0; j < g->n; j++) g->dist[i][j] = -1;
        head = 0;
        tail = 0;
        g->dist[i][i] = 0;
        q[tail++] = i;
        while (head < tail) {
            int u = q[head++];
            for (j = 0; j < g->n; j++) {
                if (g->adj[u][j] && g->dist[i][j] < 0) {
                    g->dist[i][j] = g->dist[i][u] + 1;
                    q[tail++] = j;
                }
            }
        }
    }
}

/*
 * Check a single (star_case, r, mutant_mode) tuple.
 * mutant_mode == 0: clean control (must pass).
 * mutant_mode == 1: shift +1/10 to hub and -1/10 from arm vertex 1 (preserves M_sum, breaks inverse).
 * mutant_mode == 2: perturb b_0 by -1/10 (keeps b_0 > 0, breaks telescoping identity).
 * mutant_mode == 3: force r > r_0 = 1/(k-1) (breaks w_hub >= 0).
 * mutant_mode == 4: perturb M_0 by +1/7 (breaks M(r_0) == M_0).
 */
static int check_case(const star_case_t *sc, rat_t r, int mutant_mode, int quiet) {
    star_graph_t g;
    rat_t one = rat_make(1, 1);
    rat_t zero = rat_make(0, 1);
    rat_t r2 = rat_mul(r, r);
    rat_t d = rat_div(r, rat_sub(one, r2));
    rat_t d2 = rat_mul(d, d);
    rat_t q_mul = rat_div(r2, rat_add(one, r2));
    rat_t inv_r = rat_div(one, r);
    rat_t w[MAX_V], b[MAX_V];
    rat_t G[MAX_V][MAX_V];
    rat_t M_sum = zero;
    int h = 0;
    int i, j, m;

    build_star(sc, &g);
    for (i = 0; i < sc->k; i++) h += (sc->lengths[i] - 2);

    rat_t r0 = rat_make(1, sc->k - 1);
    rat_t km1 = rat_make(sc->k - 1, 1);
    rat_t kval = rat_make(sc->k, 1);
    rat_t two = rat_make(2, 1);

    if (mutant_mode == 3) {
        r = rat_add(r0, rat_make(1, 10));
        r2 = rat_mul(r, r);
        d = rat_div(r, rat_sub(one, r2));
        d2 = rat_mul(d, d);
        q_mul = rat_div(r2, rat_add(one, r2));
        inv_r = rat_div(one, r);
    }

    /* Compute w^*(r) and check nonnegativity */
    for (i = 0; i < g.n; i++) {
        if (g.vtype[i] == 0) {
            w[i] = rat_sub(rat_add(inv_r, rat_mul(km1, r)), kval);
            if (mutant_mode == 1) w[i] = rat_add(w[i], rat_make(1, 10));
        } else if (g.vtype[i] == 1) {
            w[i] = rat_sub(rat_add(inv_r, r), two);
            if (mutant_mode == 1 && i == 1) w[i] = rat_sub(w[i], rat_make(1, 10));
        } else {
            w[i] = rat_sub(inv_r, two);
        }
        if (rat_lt(w[i], zero)) {
            if (!quiet) fprintf(stderr, "FAIL %s: negative weight w[%d]\n", sc->name, i);
            return 1;
        }
        M_sum = rat_add(M_sum, w[i]);
    }

    /* Check M(r_0) == M_0 when r == r_0 */
    rat_t M0_formula = rat_add(
        rat_mul(rat_make(h * (sc->k - 2) * (sc->k - 2), 1), rat_make(1, sc->k - 1)),
        rat_make(sc->k * (sc->k - 3), 1)
    );
    if (mutant_mode == 4) {
        M0_formula = rat_add(M0_formula, rat_make(1, 7));
    }
    if (rat_eq(r, r0) || mutant_mode == 4) {
        if (rat_eq(r, r0) && !rat_eq(M_sum, M0_formula)) {
            if (!quiet) fprintf(stderr, "FAIL %s: M(r_0) mismatch\n", sc->name);
            return 1;
        }
    }

    /* Check multipliers b_i > 0 */
    for (i = 0; i < g.n; i++) {
        b[i] = rat_sub(one, rat_mul(rat_make(g.deg_int[i], 1), q_mul));
        if (i == 0 && mutant_mode == 2) b[i] = rat_sub(b[i], rat_make(1, 10));
        if (!rat_gt(b[i], zero)) {
            if (!quiet) fprintf(stderr, "FAIL %s: non-positive multiplier b[%d]\n", sc->name, i);
            return 1;
        }
    }

    /* Build G^*(r) */
    for (i = 0; i < g.n; i++) {
        for (j = 0; j < g.n; j++) {
            G[i][j] = rat_mul(d, rat_pow(r, g.dist[i][j]));
        }
    }

    /* Verify (L_D + W) * G = I */
    for (i = 0; i < g.n; i++) {
        rat_t diag_LD = rat_make(g.vtype[i] == 0 ? sc->k : 2, 1);
        rat_t A_ii = rat_add(diag_LD, w[i]);
        for (j = 0; j < g.n; j++) {
            rat_t acc = rat_mul(A_ii, G[i][j]);
            for (m = 0; m < g.n; m++) {
                if (g.adj[i][m]) acc = rat_sub(acc, G[m][j]);
            }
            rat_t target = (i == j) ? one : zero;
            if (!rat_eq(acc, target)) {
                if (!quiet) fprintf(stderr, "FAIL %s: (A*G)[%d][%d] != delta\n", sc->name, i, j);
                return 1;
            }
        }
    }

    /* Verify telescoping identity sum_i b_i r^{2 dist(i, j)} = 1 and sum_i b_i G_{ij}^2 = d^2 */
    for (j = 0; j < g.n; j++) {
        rat_t sum_r2 = zero;
        rat_t sum_G2 = zero;
        for (i = 0; i < g.n; i++) {
            rat_t r2d = rat_pow(r2, g.dist[i][j]);
            rat_t Gij2 = rat_mul(G[i][j], G[i][j]);
            sum_r2 = rat_add(sum_r2, rat_mul(b[i], r2d));
            sum_G2 = rat_add(sum_G2, rat_mul(b[i], Gij2));
        }
        if (!rat_eq(sum_r2, one) || !rat_eq(sum_G2, d2)) {
            if (!quiet) fprintf(stderr, "FAIL %s: telescoping/quadratic sum mismatch at root %d\n", sc->name, j);
            return 1;
        }
    }

    if (!quiet) {
        printf("PASS %s r=%lld/%lld n=%d h=%d M=%lld/%lld d=%lld/%lld b0=%lld/%lld\n",
               sc->name, (long long)r.num, (long long)r.den, g.n, h,
               (long long)M_sum.num, (long long)M_sum.den,
               (long long)d.num, (long long)d.den,
               (long long)b[0].num, (long long)b[0].den);
    }
    return 0;
}

/* Verify scalar hub-Schur contradiction across rational test pairs (k, t_1..t_k, w0, r) */
static int check_hub_schur_contradiction(void) {
    /*
     * If t_i >= 0, t_i + D t_i^2 <= D with D = r/(1-r^2), 0 < r < 1, then t_i <= r.
     * And 1/D = k + w0 - sum t_i with w0 > 0 implies r < 1/(k-1).
     */
    int ks[3] = {3, 4, 5};
    int idx;
    for (idx = 0; idx < 3; idx++) {
        int k = ks[idx];
        rat_t r0 = rat_make(1, k - 1);
        rat_t r = rat_make(1, k); /* strictly < r0 */
        rat_t one = rat_make(1, 1);
        rat_t r2 = rat_mul(r, r);
        rat_t D = rat_div(r, rat_sub(one, r2));
        rat_t invD = rat_div(one, D);
        rat_t sum_t = rat_mul(rat_make(k, 1), r);
        rat_t w0 = rat_sub(rat_add(invD, sum_t), rat_make(k, 1));
        /* At r < r0, w0 > 0 and D < r0/(1-r0^2) */
        rat_t D0 = rat_div(r0, rat_sub(one, rat_mul(r0, r0)));
        if (!rat_gt(w0, rat_make(0, 1)) || !rat_lt(D, D0)) {
            fprintf(stderr, "FAIL hub-Schur witness at k=%d\n", k);
            return 1;
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    int selftest = (argc > 1 && strcmp(argv[1], "--selftest") == 0);
    star_case_t cases[] = {
        {"S(2,2,2)",   3, {2, 2, 2}},
        {"S(5,3,2)",   3, {5, 3, 2}},
        {"S(2,2,2,2)", 4, {2, 2, 2, 2}},
        {"S(6,4,4,2)", 4, {6, 4, 4, 2}},
        {"S(7,5,3,2)", 4, {7, 5, 3, 2}},
    };
    int nc = (int)(sizeof(cases) / sizeof(cases[0]));
    int i;

    for (i = 0; i < nc; i++) {
        rat_t r0 = rat_make(1, cases[i].k - 1);
        rat_t r_sub1 = rat_make(1, cases[i].k);
        rat_t r_sub2 = rat_make(1, cases[i].k + 1);
        if (check_case(&cases[i], r0, 0, 0) != 0) return 1;
        if (check_case(&cases[i], r_sub1, 0, 0) != 0) return 1;
        if (check_case(&cases[i], r_sub2, 0, 0) != 0) return 1;
    }
    if (check_hub_schur_contradiction() != 0) return 1;

    if (selftest) {
        /* Unsabotaged control must pass; all 4 sabotaged mutants must fail. */
        int m;
        star_case_t ref = {"S(5,3,2)", 3, {5, 3, 2}};
        rat_t r0 = rat_make(1, 2);
        if (check_case(&ref, r0, 0, 1) != 0) {
            fprintf(stderr, "SELFTEST FAIL: control rejected\n");
            return 1;
        }
        for (m = 1; m <= 4; m++) {
            if (check_case(&ref, r0, m, 1) == 0) {
                fprintf(stderr, "SELFTEST FAIL: mutant %d accepted\n", m);
                return 1;
            }
        }
        printf("SELFTEST PASS: 1 control accepted, 4 sabotaged mutants rejected\n");
    }

    printf("ALL_CERT_PASS\n");
    return 0;
}
