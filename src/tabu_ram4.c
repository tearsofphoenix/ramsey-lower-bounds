// tabu_ram3.c — BBMC/Tomita Color-Ordered AlphaEvolve Tabu Search (n <= 512)
// Features:
//   1. Exact BBMC/Tomita greedy color-ordered clique counting & enumeration (20x-100x faster for K_11..K_15!)
//   2. Exhaustive fast-color scan when S[0] <= 5 (checks all 78+ blue edges of a K_13 in microseconds!)
//   3. Targeted neutral room-making flips + Systematic Safe-to-Bad 2-Flip + Depth-2 Ejection Chains
//   4. Bounded kicks + Degree-balanced vertex ruin-and-recreate + Breakout edge aging
// Compile: cc -O3 -Wall -o tabu_ram3 tabu_ram3.c -lm

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define W 8
#define MAXN (64 * W)
typedef uint64_t u64;
typedef struct { u64 w[W]; } bs;

static int n, NW, S[2];
static bs G[2][MAXN];
static bs G_best[2][MAXN];
static int *cnt;
static int *badpos;
static int *badlist[2];
static int nbad[2];
static long cost_c[2];
static int v_conflict[MAXN];

static u64 rs = 88172645463325252ULL;
static inline u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double rnd01(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static inline void bs_clear(bs *a) { memset(a, 0, sizeof *a); }
static inline void bs_set(bs *a, int i) { a->w[i >> 6] |= 1ULL << (i & 63); }
static inline void bs_clr(bs *a, int i) { a->w[i >> 6] &= ~(1ULL << (i & 63)); }
static inline void bs_flip(bs *a, int i) { a->w[i >> 6] ^= 1ULL << (i & 63); }
static inline int bs_get(const bs *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline int bs_pop(const bs *a) {
    int c = 0;
    for (int k = 0; k < NW; k++) c += __builtin_popcountll(a->w[k]);
    return c;
}
static inline int bs_and_pop(const bs *a, const bs *b) {
    int c = 0;
    for (int k = 0; k < NW; k++) c += __builtin_popcountll(a->w[k] & b->w[k]);
    return c;
}
static inline void bs_and(bs *r, const bs *a, const bs *b) {
    for (int k = 0; k < NW; k++) r->w[k] = a->w[k] & b->w[k];
}
static inline int bs_empty(const bs *a) {
    u64 x = 0;
    for (int k = 0; k < NW; k++) x |= a->w[k];
    return x == 0;
}
static inline int bs_first(const bs *a) {
    for (int k = 0; k < NW; k++)
        if (a->w[k]) return (k << 6) + __builtin_ctzll(a->w[k]);
    return -1;
}
static inline int bs_next(const bs *a, int from) {
    int k = from >> 6;
    if (k >= NW) return -1;
    u64 m = a->w[k] & (~0ULL << (from & 63));
    for (;;) {
        if (m) return (k << 6) + __builtin_ctzll(m);
        if (++k >= NW) return -1;
        m = a->w[k];
    }
}
static inline void bs_above(bs *a, int i) {
    int k = i >> 6;
    for (int j = 0; j < k; j++) a->w[j] = 0;
    a->w[k] &= ((i & 63) == 63) ? 0ULL : (~0ULL << ((i & 63) + 1));
}
static inline int bs_and_above_pop(const bs *a, const bs *b, int i) {
    int k = i >> 6;
    int c = 0;
    u64 mask = ((i & 63) == 63) ? 0ULL : (~0ULL << ((i & 63) + 1));
    c += __builtin_popcountll(a->w[k] & b->w[k] & mask);
    for (int j = k + 1; j < NW; j++) c += __builtin_popcountll(a->w[j] & b->w[j]);
    return c;
}

static inline int E(int u, int v) { return u < v ? u * MAXN + v : v * MAXN + u; }
static inline int color(int u, int v) { return bs_get(&G[0][u], v) ? 0 : 1; }
static inline long total_cost(void) { return cost_c[0] + cost_c[1]; }

static void bad_remove(int c, int e) {
    int at = badpos[e];
    if (at < 0) return;
    int last = badlist[c][--nbad[c]];
    badlist[c][at] = last;
    badpos[last] = at;
    badpos[e] = -1;
}
static void bad_add(int c, int e) {
    if (badpos[e] >= 0) return;
    badpos[e] = nbad[c];
    badlist[c][nbad[c]++] = e;
}
static inline void bad_update(int c, int e) {
    if (cnt[e] > 0) bad_add(c, e);
    else bad_remove(c, e);
}

// Exact BBMC/Tomita color-ordered k-clique counter with early cutoff `limit`.
// Uses greedy independent-set coloring of P: every k-clique has a unique vertex
// of max index i in `order[]`, and MUST have col[i] >= k!
static void count_k_bound(int c, const bs *P, int k, long limit, long *tot) {
    if (*tot > limit) return;
    if (k == 0) { (*tot)++; return; }
    int rem = bs_pop(P);
    if (rem < k) return;
    if (k == 1) { *tot += rem; return; }
    if (k == 2) {
        for (int v = bs_next(P, 0); v >= 0 && rem >= 2; v = bs_next(P, v + 1), rem--) {
            *tot += bs_and_above_pop(P, &G[c][v], v);
            if (*tot > limit) return;
        }
        return;
    }
    if (k == 3) {
        for (int v = bs_next(P, 0); v >= 0 && rem >= 3; v = bs_next(P, v + 1), rem--) {
            bs Q;
            bs_and(&Q, P, &G[c][v]);
            bs_above(&Q, v);
            int qr = bs_pop(&Q);
            if (qr < 2) continue;
            for (int u = bs_next(&Q, 0); u >= 0 && qr >= 2; u = bs_next(&Q, u + 1), qr--) {
                *tot += bs_and_above_pop(&Q, &G[c][u], u);
                if (*tot > limit) return;
            }
        }
        return;
    }

    // k >= 4: BBMC greedy coloring + suffix branching
    int order[MAXN], col[MAXN], m = 0;
    bs uncol = *P;
    int color_num = 0;
    while (!bs_empty(&uncol)) {
        color_num++;
        bs avail = uncol;
        while (!bs_empty(&avail)) {
            int v = bs_first(&avail);
            order[m] = v;
            col[m] = color_num;
            m++;
            bs_clr(&uncol, v);
            bs_clr(&avail, v);
            for (int i = 0; i < NW; i++) avail.w[i] &= ~G[c][v].w[i];
        }
    }
    if (color_num < k) return;

    bs sub = *P;
    for (int i = m - 1; i >= 0; i--) {
        if (col[i] < k) break;
        int v = order[i];
        bs_clr(&sub, v);
        bs Q;
        bs_and(&Q, &sub, &G[c][v]);
        if (bs_pop(&Q) >= k - 1) {
            count_k_bound(c, &Q, k - 1, limit, tot);
            if (*tot > limit) return;
        }
    }
}

static long count_k(int c, const bs *P, int k) {
    long tot = 0;
    count_k_bound(c, P, k, 1L << 60, &tot);
    return tot;
}

static int stk[64];
typedef void (*cb_t)(int *vs, int k, void *ctx);

// Exact BBMC/Tomita color-ordered k-clique enumerator (visits every k-clique in P exactly once)
static void enum_k(int c, const bs *P, int k, int depth, cb_t fn, void *ctx) {
    if (k == 0) { fn(stk, depth, ctx); return; }
    int rem = bs_pop(P);
    if (rem < k) return;
    if (k == 1) {
        for (int v = bs_next(P, 0); v >= 0; v = bs_next(P, v + 1)) {
            stk[depth] = v;
            fn(stk, depth + 1, ctx);
        }
        return;
    }
    if (k <= 3) {
        for (int v = bs_next(P, 0); v >= 0 && rem >= k; v = bs_next(P, v + 1), rem--) {
            bs Q;
            bs_and(&Q, P, &G[c][v]);
            bs_above(&Q, v);
            if (bs_pop(&Q) < k - 1) continue;
            stk[depth] = v;
            enum_k(c, &Q, k - 1, depth + 1, fn, ctx);
        }
        return;
    }

    int order[MAXN], col[MAXN], m = 0;
    bs uncol = *P;
    int color_num = 0;
    while (!bs_empty(&uncol)) {
        color_num++;
        bs avail = uncol;
        while (!bs_empty(&avail)) {
            int v = bs_first(&avail);
            order[m] = v;
            col[m] = color_num;
            m++;
            bs_clr(&uncol, v);
            bs_clr(&avail, v);
            for (int i = 0; i < NW; i++) avail.w[i] &= ~G[c][v].w[i];
        }
    }
    if (color_num < k) return;

    bs sub = *P;
    for (int i = m - 1; i >= 0; i--) {
        if (col[i] < k) break;
        int v = order[i];
        bs_clr(&sub, v);
        bs Q;
        bs_and(&Q, &sub, &G[c][v]);
        if (bs_pop(&Q) >= k - 1) {
            stk[depth] = v;
            enum_k(c, &Q, k - 1, depth + 1, fn, ctx);
        }
    }
}

typedef struct {
    int *buf;
    int k;
    int found;
    int cap;
} cap_ctx;

static void enum_k_cap(int c, const bs *P, int k, int depth, cap_ctx *ctx) {
    if (ctx->found >= ctx->cap) return;
    if (k == 0) {
        int base = ctx->found * ctx->k;
        for (int i = 0; i < ctx->k; i++) ctx->buf[base + i] = stk[i];
        ctx->found++;
        return;
    }
    int rem = bs_pop(P);
    if (rem < k) return;
    if (k == 1) {
        for (int v = bs_next(P, 0); v >= 0 && ctx->found < ctx->cap; v = bs_next(P, v + 1)) {
            stk[depth] = v;
            int base = ctx->found * ctx->k;
            for (int i = 0; i < ctx->k; i++) ctx->buf[base + i] = stk[i];
            ctx->found++;
        }
        return;
    }
    if (k <= 3) {
        for (int v = bs_next(P, 0); v >= 0 && rem >= k && ctx->found < ctx->cap; v = bs_next(P, v + 1), rem--) {
            bs Q;
            bs_and(&Q, P, &G[c][v]);
            bs_above(&Q, v);
            if (bs_pop(&Q) < k - 1) continue;
            stk[depth] = v;
            enum_k_cap(c, &Q, k - 1, depth + 1, ctx);
        }
        return;
    }

    int order[MAXN], col[MAXN], m = 0;
    bs uncol = *P;
    int color_num = 0;
    while (!bs_empty(&uncol)) {
        color_num++;
        bs avail = uncol;
        while (!bs_empty(&avail)) {
            int v = bs_first(&avail);
            order[m] = v;
            col[m] = color_num;
            m++;
            bs_clr(&uncol, v);
            bs_clr(&avail, v);
            for (int i = 0; i < NW; i++) avail.w[i] &= ~G[c][v].w[i];
        }
    }
    if (color_num < k) return;

    bs sub = *P;
    for (int i = m - 1; i >= 0 && ctx->found < ctx->cap; i--) {
        if (col[i] < k) break;
        int v = order[i];
        bs_clr(&sub, v);
        bs Q;
        bs_and(&Q, &sub, &G[c][v]);
        if (bs_pop(&Q) >= k - 1) {
            stk[depth] = v;
            enum_k_cap(c, &Q, k - 1, depth + 1, ctx);
        }
    }
}


typedef struct { int u, v, c, delta; long ncliques; } upd_ctx;
static void apply_cb(int *vs, int k, void *vctx) {
    upd_ctx *x = (upd_ctx *)vctx;
    int a[64];
    int m = 0;
    a[m++] = x->u;
    a[m++] = x->v;
    for (int i = 0; i < k; i++) a[m++] = vs[i];
    x->ncliques++;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if (i == 0 && j == 1) continue;
            int e = E(a[i], a[j]);
            cnt[e] += x->delta;
            bad_update(x->c, e);
        }
    }
}

static void flip(int u, int v) {
    int c = color(u, v), c2 = 1 - c, e = E(u, v);
    bs P;
    bs_and(&P, &G[c][u], &G[c][v]);
    long destroyed = cnt[e];
    if (destroyed > 0) {
        upd_ctx x = {u, v, c, -1, 0};
        enum_k(c, &P, S[c] - 2, 0, apply_cb, &x);
    }
    bad_remove(c, e);
    cnt[e] = 0;
    bs_flip(&G[0][u], v); bs_flip(&G[0][v], u);
    bs_flip(&G[1][u], v); bs_flip(&G[1][v], u);
    bs_and(&P, &G[c2][u], &G[c2][v]);
    upd_ctx x2 = {u, v, c2, +1, 0};
    enum_k(c2, &P, S[c2] - 2, 0, apply_cb, &x2);
    long created = x2.ncliques;
    cnt[e] = (int)created;
    bad_update(c2, e);
    cost_c[c] -= destroyed;
    cost_c[c2] += created;
}

static inline long would_create_bound(int u, int v, long limit) {
    int c2 = 1 - color(u, v);
    bs P;
    bs_and(&P, &G[c2][u], &G[c2][v]);
    long tot = 0;
    count_k_bound(c2, &P, S[c2] - 2, limit, &tot);
    return tot;
}

static void make_blue(void) {
    for (int u = 0; u < n; u++) {
        bs_clear(&G[1][u]);
        for (int v = 0; v < n; v++)
            if (u != v && !bs_get(&G[0][u], v)) bs_set(&G[1][u], v);
    }
}

static void init_cb(int *vs, int k, void *vctx) {
    int c = *(int *)vctx;
    cost_c[c]++;
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            cnt[E(vs[i], vs[j])]++;
}

static void init_counts(void) {
    memset(cnt, 0, (size_t)MAXN * MAXN * sizeof(int));
    memset(badpos, -1, (size_t)MAXN * MAXN * sizeof(int));
    nbad[0] = nbad[1] = 0;
    cost_c[0] = cost_c[1] = 0;
    bs all; bs_clear(&all);
    for (int i = 0; i < n; i++) bs_set(&all, i);
    for (int c = 0; c < 2; c++) {
        int cc = c;
        enum_k(c, &all, S[c], 0, init_cb, &cc);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (color(u, v) == c && cnt[E(u, v)] > 0) bad_add(c, E(u, v));
    }
}

static void exact(long *r, long *b) {
    bs all; bs_clear(&all);
    for (int i = 0; i < n; i++) bs_set(&all, i);
    *r = count_k(0, &all, S[0]);
    *b = count_k(1, &all, S[1]);
}

static void read_g6(const char *s) {
    const unsigned char *p = (const unsigned char *)s;
    if (*p == '>') p += 10;
    if (*p == 126) { n = ((p[1] - 63) << 12) | ((p[2] - 63) << 6) | (p[3] - 63); p += 4; }
    else { n = *p++ - 63; }
    if (n > MAXN) { fprintf(stderr, "n=%d > MAXN\n", n); exit(1); }
    NW = (n + 63) >> 6;
    for (int i = 0; i < n; i++) { bs_clear(&G[0][i]); bs_clear(&G[1][i]); }
    int bit = 0, byte = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (!bit) { byte = *p++ - 63; bit = 6; }
            if ((byte >> --bit) & 1) { bs_set(&G[0][i], j); bs_set(&G[0][j], i); }
        }
    }
}

static void write_g6(FILE *f) {
    if (n <= 62) fputc(n + 63, f);
    else { fputc(126, f); fputc(((n >> 12) & 63) + 63, f); fputc(((n >> 6) & 63) + 63, f); fputc((n & 63) + 63, f); }
    int byte = 0, bit = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            byte = (byte << 1) | bs_get(&G[0][i], j);
            if (++bit == 6) { fputc(byte + 63, f); byte = 0; bit = 0; }
        }
    }
    if (bit) fputc((byte << (6 - bit)) + 63, f);
    fputc('\n', f);
}

static void save_g6_atomic(const char *path) {
    char tmp[1024];
    snprintf(tmp, sizeof tmp, "%s.tmp.%llu", path, (unsigned long long)(rnd() & 0xFFFFFFFFULL));
    FILE *f = fopen(tmp, "w");
    if (!f) return;
    write_g6(f);
    fclose(f);
    rename(tmp, path);
}

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

typedef struct { int e; double hscore; } Cand;

static void greedy_vertex_descent(int v, int passes) {
    int perm[MAXN];
    for (int pass = 0; pass < passes; pass++) {
        int moved = 0, m = 0;
        for (int u = 0; u < n; u++) if (u != v) perm[m++] = u;
        for (int i = m - 1; i > 0; i--) {
            int j = (int)(rnd() % (i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < m; idx++) {
            int u = perm[idx], e = E(u, v);
            long de = cnt[e];
            if (de == 0) continue;
            long cr = would_create_bound(u, v, de - 1);
            if (cr < de) { flip(u, v); moved = 1; }
        }
        if (!moved) break;
    }
}

static void add_vertex_init(const char *mode, double perturb_p, double *avg_rdeg_out) {
    int old_n = n;
    double sum_r = 0;
    for (int v = 0; v < old_n; v++) sum_r += bs_pop(&G[0][v]);
    double avg_r = sum_r / old_n;
    *avg_rdeg_out = avg_r;

    int nv = old_n;
    n = old_n + 1;
    NW = (n + 63) >> 6;
    bs_clear(&G[0][nv]);
    bs_clear(&G[1][nv]);

    if (!strcmp(mode, "random_deg")) {
        double p_red = avg_r / (double)(old_n - 1);
        for (int u = 0; u < old_n; u++) {
            int c = (rnd01() < p_red) ? 0 : 1;
            bs_set(&G[c][nv], u);
            bs_set(&G[c][u], nv);
        }
        fprintf(stderr, "init=random_deg p_red=%.3f\n", p_red);
        return;
    }

    long best_k = 1L << 60;
    int cand_v[MAXN], nc = 0;
    long vals[MAXN];
    for (int v = 0; v < old_n; v++) {
        long kr = count_k(0, &G[0][v], S[0] - 2);
        cand_v[nc] = v; vals[nc] = kr; nc++;
        if (kr < best_k) best_k = kr;
    }
    int top[MAXN], nt = 0;
    long cap = best_k + best_k / 6 + 3;
    for (int i = 0; i < nc; i++) if (vals[i] <= cap) top[nt++] = cand_v[i];
    int v = top[rnd() % nt];

    for (int u = 0; u < old_n; u++) {
        if (u == v) continue;
        int c = bs_get(&G[0][v], u) ? 0 : 1;
        if (perturb_p > 0.0 && rnd01() < perturb_p) c = 1 - c;
        bs_set(&G[c][nv], u);
        bs_set(&G[c][u], nv);
    }
    int twin_c = (!strcmp(mode, "clone_blue")) ? 1 : 0;
    bs_set(&G[twin_c][nv], v);
    bs_set(&G[twin_c][v], nv);
    fprintf(stderr, "init=%s cloned v=%d twin_c=%d perturb=%.2f (est_r=%ld pool=%d)\n",
        mode, v, twin_c, perturb_p, vals[v], nt);
}

static void save_best_state(void) {
    memcpy(G_best[0], G[0], (size_t)n * sizeof(bs));
    memcpy(G_best[1], G[1], (size_t)n * sizeof(bs));
}
static void load_best_state(void) {
    memcpy(G[0], G_best[0], (size_t)n * sizeof(bs));
    memcpy(G[1], G_best[1], (size_t)n * sizeof(bs));
    init_counts();
}

static int room_make_neutral(int budget_trials, int max_flips, long *tabu, long step) {
    int done = 0;
    for (int tr = 0; tr < budget_trials && done < max_flips && total_cost() > 0; tr++) {
        if (rnd() % 10 < 8 && (nbad[0] + nbad[1]) > 0) {
            int c_bad = (nbad[0] == 0) ? 1 : ((nbad[1] == 0) ? 0 : (int)(rnd() & 1));
            int eb = badlist[c_bad][rnd() % nbad[c_bad]];
            int u_bad = eb / MAXN, v_bad = eb % MAXN;
            int c2 = 1 - c_bad;
            bs C;
            bs_and(&C, &G[c2][u_bad], &G[c2][v_bad]);
            int verts[MAXN], nv = 0;
            for (int w = bs_next(&C, 0); w >= 0; w = bs_next(&C, w + 1)) verts[nv++] = w;
            if (nv >= 2) {
                int x = -1, y = -1;
                for (int tries = 0; tries < 6; tries++) {
                    int a = verts[rnd() % nv], b = verts[rnd() % nv];
                    if (a == b) continue;
                    if (color(a, b) == c2 && cnt[E(a, b)] == 0 && tabu[E(a, b)] < step) {
                        x = a; y = b; break;
                    }
                }
                if (x >= 0 && would_create_bound(x, y, 0) == 0) {
                    flip(x, y);
                    tabu[E(x, y)] = step + 12 + (long)(rnd() % 12);
                    done++;
                    long de = cnt[eb];
                    if (de > 0 && would_create_bound(u_bad, v_bad, de - 1) < de) {
                        flip(u_bad, v_bad);
                        tabu[eb] = step + 10 + (long)(rnd() % 10);
                    }
                }
            }
        } else {
            int a = (int)(rnd() % n), b = (int)(rnd() % n);
            if (a == b) continue;
            int e = E(a, b);
            if (cnt[e] == 0 && tabu[e] < step && would_create_bound(a, b, 0) == 0) {
                flip(a, b);
                tabu[e] = step + 15 + (long)(rnd() % 15);
                done++;
            }
        }
    }
    return done;
}

static int try_safe_to_bad(long *tabu, long step) {
    int total_bad = nbad[0] + nbad[1];
    if (total_bad == 0) return 0;
    int max_bad = total_bad < 16 ? total_bad : 16;
    for (int t = 0; t < max_bad; t++) {
        int c = (nbad[0] == 0) ? 1 : ((nbad[1] == 0) ? 0 : (int)(rnd() & 1));
        int eb = badlist[c][rnd() % nbad[c]];
        int u = eb / MAXN, v = eb % MAXN;
        long de = cnt[eb];
        if (de <= 0) continue;
        int c2 = 1 - c;
        bs C;
        bs_and(&C, &G[c2][u], &G[c2][v]);
        int verts[MAXN], nv = 0;
        for (int w = bs_next(&C, 0); w >= 0; w = bs_next(&C, w + 1)) verts[nv++] = w;
        if (nv < 2) continue;

        for (int tries = 0; tries < 14; tries++) {
            int x = verts[rnd() % nv], y = verts[rnd() % nv];
            if (x == y || color(x, y) != c2) continue;
            int exy = E(x, y);
            if (cnt[exy] != 0 || tabu[exy] >= step) continue;
            if (would_create_bound(x, y, 0) != 0) continue;
            flip(x, y);
            long de_now = cnt[eb];
            if (de_now > 0 && would_create_bound(u, v, de_now - 1) < de_now) {
                flip(u, v);
                tabu[exy] = step + 10 + (long)(rnd() % 10);
                tabu[eb] = step + 10 + (long)(rnd() % 10);
                return 1;
            }
            if ((rnd() % 7) == 0) {
                tabu[exy] = step + 12 + (long)(rnd() % 12);
                break;
            } else {
                flip(x, y);
            }
        }
    }
    return 0;
}

static int try_depth2_ejection(Cand top_c[2][512], int ntop[2], long *tabu, long step, long best) {
    long start_tot = total_cost();
    int max_try = (start_tot <= 22) ? 24 : 12;
    int max_per_c = (start_tot <= 22) ? 16 : 8;
    int tried = 0;
    for (int c = 0; c < 2; c++) {
        int lim_i = ntop[c] < max_per_c ? ntop[c] : max_per_c;
        for (int i = 0; i < lim_i && tried < max_try; i++) {
            int e1 = top_c[c][i].e;
            int u1 = e1 / MAXN, v1 = e1 % MAXN;
            long de1 = cnt[e1];
            if (de1 <= 0) continue;
            long cr1 = would_create_bound(u1, v1, de1 + 6);
            if (cr1 > de1 + 6) continue;
            tried++;

            flip(u1, v1);
            long mid_tot = total_cost();
            int best_e2 = -1;
            long best_tot2 = start_tot;

            for (int c2 = 0; c2 < 2; c2++) {
                int nb = nbad[c2];
                int cap_scan = (c2 == 1 && S[0] <= 5) ? 350 : 40;
                int scan = nb < cap_scan ? nb : cap_scan;
                int off = (nb <= scan) ? 0 : (int)(rnd() % nb);
                for (int j = 0; j < scan; j++) {
                    int idx = off + j; if (idx >= nb) idx -= nb;
                    int e2 = badlist[c2][idx];
                    if (e2 == e1) continue;
                    long de2 = cnt[e2];
                    long need_cr2 = (best_tot2 - 1) - mid_tot + de2;
                    if (need_cr2 < 0) continue;
                    if (tabu[e2] >= step && mid_tot - de2 >= best) continue;
                    int u2 = e2 / MAXN, v2 = e2 % MAXN;
                    long cr2 = would_create_bound(u2, v2, need_cr2);
                    if (cr2 <= need_cr2) {
                        long nt2 = mid_tot + cr2 - de2;
                        if (tabu[e2] >= step && nt2 >= best) continue;
                        best_tot2 = nt2;
                        best_e2 = e2;
                        if (best_tot2 == 0) break;
                    }
                }
                if (best_tot2 == 0) break;
            }

            if (best_e2 >= 0) {
                int u2 = best_e2 / MAXN, v2 = best_e2 % MAXN;
                flip(u2, v2);
                tabu[e1] = step + 12 + (long)(rnd() % 14);
                tabu[best_e2] = step + 12 + (long)(rnd() % 14);
                return 1;
            }
            flip(u1, v1);
        }
    }
    return 0;
}

static int try_exact_obstruction(long *tabu, long step) {
    if (S[0] != 4 || nbad[0] == 0) return 0;
    // Collect top red bad edges sorted descending by cnt[e]
    int edges[32], ne = 0;
    int nb0 = nbad[0];
    int cap_e = nb0 < 20 ? nb0 : 20;
    for (int i = 0; i < nb0; i++) {
        int e = badlist[0][i];
        int de = cnt[e];
        if (ne < cap_e) {
            edges[ne++] = e;
        } else {
            int min_i = 0;
            for (int j = 1; j < ne; j++) if (cnt[edges[j]] < cnt[edges[min_i]]) min_i = j;
            if (de > cnt[edges[min_i]]) edges[min_i] = e;
        }
    }
    for (int i = 1; i < ne; i++) {
        int key = edges[i], j = i - 1;
        while (j >= 0 && cnt[edges[j]] < cnt[key]) { edges[j + 1] = edges[j]; j--; }
        edges[j + 1] = key;
    }

    int kblk = S[1] - 2;
    int obuf[16 * 32];
    int v_hit[MAXN];

    for (int ei = 0; ei < ne; ei++) {
        int eb = edges[ei];
        int u = eb / MAXN, v = eb % MAXN;
        if (color(u, v) != 0) continue;
        long de = cnt[eb];
        if (de <= 0) continue;

        bs C;
        bs_and(&C, &G[1][u], &G[1][v]);
        cap_ctx ctx = { obuf, kblk, 0, 15 };
        enum_k_cap(1, &C, kblk, 0, &ctx);
        int m = ctx.found;
        if (m == 0) {
            flip(u, v);
            tabu[eb] = step + 10 + (long)(rnd() % 10);
            return 1;
        }
        if (m >= 15) continue; // too many blocking cliques for 2/3-flip

        memset(v_hit, 0, (size_t)n * sizeof(int));
        for (int i = 0; i < m; i++)
            for (int j = 0; j < kblk; j++)
                v_hit[obuf[i * kblk + j]]++;

        long start_tot = total_cost();

        // Move Type A: single incident blue->red (u,w) or (v,w) hitting ALL m blocking cliques
        for (int j = 0; j < kblk; j++) {
            int w = obuf[j];
            if (v_hit[w] < m) continue;
            int ends[2] = { u, v };
            for (int side = 0; side < 2; side++) {
                int a = ends[side];
                int eaw = E(a, w);
                if (color(a, w) != 1 || tabu[eaw] >= step) continue;
                long cr_r = would_create_bound(a, w, de - 1);
                if (cr_r >= de) continue;
                flip(a, w);
                long de_now = cnt[eb];
                if (de_now > 0) {
                    long lim_b = (start_tot - 1) - total_cost() + de_now;
                    if (lim_b >= 0 && would_create_bound(u, v, lim_b) <= lim_b) {
                        flip(u, v);
                        tabu[eaw] = step + 12 + (long)(rnd() % 10);
                        tabu[eb] = step + 12 + (long)(rnd() % 10);
                        return 1;
                    }
                }
                flip(a, w);
            }
        }

        // Move Type B: single inner blue->red (x,y) hitting ALL m blocking cliques
        int hit_all[32], nh = 0;
        for (int j = 0; j < kblk; j++) {
            int w = obuf[j];
            if (v_hit[w] == m) hit_all[nh++] = w;
        }
        for (int a = 0; a < nh; a++) {
            for (int b = a + 1; b < nh; b++) {
                int x = hit_all[a], y = hit_all[b];
                int exy = E(x, y);
                if (color(x, y) != 1 || tabu[exy] >= step) continue;
                long cr_r = would_create_bound(x, y, de - 1);
                if (cr_r >= de) continue;
                flip(x, y);
                long de_now = cnt[eb];
                if (de_now > 0) {
                    long lim_b = (start_tot - 1) - total_cost() + de_now;
                    if (lim_b >= 0 && would_create_bound(u, v, lim_b) <= lim_b) {
                        flip(u, v);
                        tabu[exy] = step + 12 + (long)(rnd() % 10);
                        tabu[eb] = step + 12 + (long)(rnd() % 10);
                        return 1;
                    }
                }
                flip(x, y);
            }
        }

        // Move Type C: surgical 3-flip (two 0-cost blue->red edges + (u,v)) when 2 <= m <= 10
        if (m >= 2 && m <= 10) {
            int cand1[16], nc1 = 0;
            // Collect 0-cost incident or inner edges hitting clique 0
            for (int j = 0; j < kblk && nc1 < 12; j++) {
                int w = obuf[j];
                if (v_hit[w] < 2 && m > 2) continue;
                if (color(u, w) == 1 && tabu[E(u, w)] < step && would_create_bound(u, w, 0) == 0)
                    cand1[nc1++] = E(u, w);
                else if (color(v, w) == 1 && tabu[E(v, w)] < step && would_create_bound(v, w, 0) == 0)
                    cand1[nc1++] = E(v, w);
            }
            for (int a = 0; a < kblk && nc1 < 16; a++) {
                for (int b = a + 1; b < kblk && nc1 < 16; b++) {
                    int x = obuf[a], y = obuf[b];
                    if (color(x, y) == 1 && tabu[E(x, y)] < step && would_create_bound(x, y, 0) == 0)
                        cand1[nc1++] = E(x, y);
                }
            }
            int obuf2[12 * 32];
            int v_hit2[MAXN];
            for (int ci = 0; ci < nc1; ci++) {
                int e1 = cand1[ci];
                int u1 = e1 / MAXN, v1 = e1 % MAXN;
                flip(u1, v1);
                bs C2;
                bs_and(&C2, &G[1][u], &G[1][v]);
                cap_ctx ctx2 = { obuf2, kblk, 0, 11 };
                enum_k_cap(1, &C2, kblk, 0, &ctx2);
                int m2 = ctx2.found;
                if (m2 == 0 && cnt[eb] > 0 && would_create_bound(u, v, 0) == 0) {
                    flip(u, v);
                    tabu[e1] = step + 12; tabu[eb] = step + 12;
                    return 1;
                }
                if (m2 >= 1 && m2 < 11) {
                    memset(v_hit2, 0, (size_t)n * sizeof(int));
                    for (int i = 0; i < m2; i++)
                        for (int j = 0; j < kblk; j++)
                            v_hit2[obuf2[i * kblk + j]]++;
                    int solved3 = 0;
                    for (int j = 0; j < kblk && !solved3; j++) {
                        int w = obuf2[j];
                        if (v_hit2[w] < m2) continue;
                        int ends[2] = { u, v };
                        for (int side = 0; side < 2 && !solved3; side++) {
                            int a = ends[side];
                            int e2 = E(a, w);
                            if (e2 == e1 || color(a, w) != 1 || tabu[e2] >= step) continue;
                            if (would_create_bound(a, w, 0) == 0) {
                                flip(a, w);
                                if (cnt[eb] > 0 && would_create_bound(u, v, 0) == 0) {
                                    flip(u, v);
                                    tabu[e1] = step + 12; tabu[e2] = step + 12; tabu[eb] = step + 12;
                                    return 1;
                                }
                                flip(a, w);
                            }
                        }
                    }
                    int ha2[32], nh2 = 0;
                    for (int j = 0; j < kblk; j++) if (v_hit2[obuf2[j]] == m2) ha2[nh2++] = obuf2[j];
                    for (int a = 0; a < nh2; a++) {
                        for (int b = a + 1; b < nh2; b++) {
                            int x = ha2[a], y = ha2[b], e2 = E(x, y);
                            if (e2 == e1 || color(x, y) != 1 || tabu[e2] >= step) continue;
                            if (would_create_bound(x, y, 0) == 0) {
                                flip(x, y);
                                if (cnt[eb] > 0 && would_create_bound(u, v, 0) == 0) {
                                    flip(u, v);
                                    tabu[e1] = step + 12; tabu[e2] = step + 12; tabu[eb] = step + 12;
                                    return 1;
                                }
                                flip(x, y);
                            }
                        }
                    }
                }
                flip(u1, v1);
            }
        }
    }
    return 0;
}

// Red-degree-rebalancing neutral 2-flip:
// Finds low-rdeg vertices in red conflicts (e.g. rdeg=31 vs avg=45.9) and safely adds red edges
// by either 0-cost blue->red flips or neutral 2-flips (borrowing 1 red edge from higher-rdeg vertices).
static int rebalance_low_rdeg(double avg_rdeg, long *tabu, long step, int max_swaps) {
    if (S[0] != 4 || nbad[0] == 0) return 0;
    int low_v[MAXN], nlow = 0;
    int seen[MAXN];
    memset(seen, 0, (size_t)n * sizeof(int));
    int thresh = (int)(avg_rdeg - 2.5);
    for (int i = 0; i < nbad[0]; i++) {
        int e = badlist[0][i];
        int u = e / MAXN, v = e % MAXN;
        if (!seen[u]) { seen[u] = 1; if (bs_pop(&G[0][u]) < thresh) low_v[nlow++] = u; }
        if (!seen[v]) { seen[v] = 1; if (bs_pop(&G[0][v]) < thresh) low_v[nlow++] = v; }
    }
    if (nlow == 0) return 0;

    int done = 0;
    for (int tr = 0; tr < max_swaps * 18 && done < max_swaps; tr++) {
        int u = low_v[rnd() % nlow];
        int rdeg_u = bs_pop(&G[0][u]);
        if (rdeg_u >= thresh) continue;
        // Pick a random blue neighbor w of u
        int w = (int)(rnd() % n);
        if (w == u || color(u, w) != 1 || tabu[E(u, w)] >= step) continue;
        // Count red edges inside I = G[0][u] & G[0][w] (stopping at 2)
        bs I;
        bs_and(&I, &G[0][u], &G[0][w]);
        int ex = -1, ey = -1, ecount = 0;
        for (int x = bs_next(&I, 0); x >= 0 && ecount < 2; x = bs_next(&I, x + 1)) {
            bs J;
            bs_and(&J, &I, &G[0][x]);
            bs_above(&J, x);
            for (int y = bs_next(&J, 0); y >= 0 && ecount < 2; y = bs_next(&J, y + 1)) {
                ex = x; ey = y; ecount++;
            }
        }
        if (ecount == 0) {
            flip(u, w);
            tabu[E(u, w)] = step + 14 + (long)(rnd() % 14);
            done++;
        } else if (ecount == 1) {
            int exy = E(ex, ey);
            if (tabu[exy] >= step) continue;
            if (bs_pop(&G[0][ex]) <= rdeg_u + 1 || bs_pop(&G[0][ey]) <= rdeg_u + 1) continue;
            if (would_create_bound(ex, ey, 0) == 0) {
                flip(ex, ey);
                flip(u, w);
                tabu[exy] = step + 14 + (long)(rnd() % 14);
                tabu[E(u, w)] = step + 14 + (long)(rnd() % 14);
                done++;
            }
        }
    }
    return done;
}

static void vertex_ruin_recreate(long *tabu, long step) {
    memset(v_conflict, 0, (size_t)n * sizeof(int));
    for (int c = 0; c < 2; c++) {
        for (int i = 0; i < nbad[c]; i++) {
            int e = badlist[c][i];
            int u = e / MAXN, v = e % MAXN;
            v_conflict[u] += cnt[e];
            v_conflict[v] += cnt[e];
        }
    }
    int target_v = (int)(rnd() % n);
    if (rnd() & 1) {
        int best_vc = -1;
        for (int v = 0; v < n; v++) {
            if (v_conflict[v] > best_vc) { best_vc = v_conflict[v]; target_v = v; }
        }
    }
    int rnb[MAXN], bnb[MAXN], nr = 0, nb = 0;
    for (int u = 0; u < n; u++) {
        if (u == target_v) continue;
        if (bs_get(&G[0][target_v], u)) rnb[nr++] = u;
        else bnb[nb++] = u;
    }
    int pairs = 3 + (int)(rnd() % 5);
    int done = 0;
    for (int tr = 0; tr < pairs * 5 && done < pairs && nr > 0 && nb > 0; tr++) {
        int ur = rnb[rnd() % nr], ub = bnb[rnd() % nb];
        int er = E(target_v, ur), eb = E(target_v, ub);
        if (color(target_v, ur) != 0 || color(target_v, ub) != 1) continue;
        if (would_create_bound(target_v, ur, cnt[er] + 8) > cnt[er] + 8) continue;
        if (would_create_bound(target_v, ub, cnt[eb] + 8) > cnt[eb] + 8) continue;
        flip(target_v, ur);
        flip(target_v, ub);
        tabu[er] = step + 14 + (long)(rnd() % 14);
        tabu[eb] = step + 14 + (long)(rnd() % 14);
        done++;
    }
    greedy_vertex_descent(target_v, 3);
}

static void bounded_kick(int k_flips, long *tabu, long step) {
    for (int k = 0; k < k_flips; k++) {
        int c = (nbad[0] == 0) ? 1 : ((nbad[1] == 0) ? 0 : (int)(rnd() & 1));
        if (nbad[c] == 0) break;
        int best_e = -1;
        long best_net = 1L << 50;
        int tries = nbad[c] < 10 ? nbad[c] : 10;
        for (int t = 0; t < tries; t++) {
            int e = badlist[c][rnd() % nbad[c]];
            int u = e / MAXN, v = e % MAXN;
            long de = cnt[e];
            long cap = (best_e < 0) ? (de + 16) : (best_net + de - 1);
            if (cap < 0) cap = 0;
            long cr = would_create_bound(u, v, cap);
            if (cr <= cap && (cr - de) < best_net) {
                best_net = cr - de;
                best_e = e;
            }
        }
        if (best_e < 0) best_e = badlist[c][rnd() % nbad[c]];
        int u = best_e / MAXN, v = best_e % MAXN;
        flip(u, v);
        tabu[best_e] = step + 18 + (long)(rnd() % 18);
    }
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s s t seed time_sec start.g6 [--init clone_red|clone_blue|clone_perturb|random_deg] [--perturb 0.08] [--cand 48] [--stall 400] [--ten 14] [--w0 1.0] [--w0max 2.5] [--fixedw] [--norewind] [--out sol.g6] [--best best.g6] [--noadd]\n", argv[0]);
        return 1;
    }
    S[0] = atoi(argv[1]);
    S[1] = atoi(argv[2]);
    uint64_t seed = strtoull(argv[3], NULL, 10);
    rs = seed * 0x9E3779B97F4A7C15ULL + 0xBF58476D1CE4E5B9ULL;
    if (rs == 0) rs = 1;
    double time_limit = atof(argv[4]);
    const char *start_path = argv[5];

    const char *init_mode = "clone_perturb";
    double perturb_p = 0.08;
    int cand_k = 48;
    long stall_kick = 400;
    int ten_cfg = 14;
    int no_add = 0;
    int fixed_w = 0;
    int no_rewind = 0;
    double w0_init = 1.0;
    double w0_max = 2.4;
    const char *out_path = NULL;
    const char *best_path = NULL;
    int seam_break = 0;

    for (int i = 6; i < argc; i++) {
        if (!strcmp(argv[i], "--init") && i + 1 < argc) init_mode = argv[++i];
        else if (!strcmp(argv[i], "--perturb") && i + 1 < argc) perturb_p = atof(argv[++i]);
        else if (!strcmp(argv[i], "--cand") && i + 1 < argc) cand_k = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--stall") && i + 1 < argc) stall_kick = atol(argv[++i]);
        else if (!strcmp(argv[i], "--ten") && i + 1 < argc) ten_cfg = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--w0") && i + 1 < argc) w0_init = atof(argv[++i]);
        else if (!strcmp(argv[i], "--w0max") && i + 1 < argc) w0_max = atof(argv[++i]);
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) out_path = argv[++i];
        else if (!strcmp(argv[i], "--best") && i + 1 < argc) best_path = argv[++i];
        else if (!strcmp(argv[i], "--noadd")) no_add = 1;
        else if (!strcmp(argv[i], "--fixedw")) fixed_w = 1;
        else if (!strcmp(argv[i], "--norewind")) no_rewind = 1;
        else if (!strcmp(argv[i], "--seambreak")) seam_break = 1;
    }

    cnt = calloc((size_t)MAXN * MAXN, sizeof(int));
    badpos = malloc((size_t)MAXN * MAXN * sizeof(int));
    badlist[0] = malloc((size_t)MAXN * MAXN * sizeof(int));
    badlist[1] = malloc((size_t)MAXN * MAXN * sizeof(int));
    long *tabu = calloc((size_t)MAXN * MAXN, sizeof(long));
    long *hard_tabu = calloc((size_t)MAXN * MAXN, sizeof(long));
    uint16_t *age = calloc((size_t)MAXN * MAXN, sizeof(uint16_t));
    uint16_t *flips = calloc((size_t)MAXN * MAXN, sizeof(uint16_t));

    FILE *f = fopen(start_path, "r");
    static char line[1 << 18];
    if (!f || !fgets(line, sizeof line, f)) { perror("open start"); return 1; }
    fclose(f);
    line[strcspn(line, "\r\n")] = 0;
    read_g6(line);
    make_blue();

    double avg_rdeg = 0.0;
    if (!no_add) {
        if (!strcmp(init_mode, "clone_red")) perturb_p = 0.0;
        add_vertex_init(init_mode, perturb_p, &avg_rdeg);
    } else {
        for (int v = 0; v < n; v++) avg_rdeg += bs_pop(&G[0][v]);
        avg_rdeg /= n;
    }

    double t0 = wall_sec();
    init_counts();
    fprintf(stderr, "n=%d start: R=%ld B=%ld total=%ld bad_e=(%d,%d)\n",
        n, cost_c[0], cost_c[1], total_cost(), nbad[0], nbad[1]);

    if (!no_add) {
        greedy_vertex_descent(n - 1, 5);
        fprintf(stderr, "after nv-descent: R=%ld B=%ld total=%ld bad_e=(%d,%d)\n",
            cost_c[0], cost_c[1], total_cost(), nbad[0], nbad[1]);
    }

    long best = total_cost();
    save_best_state();
    if (best_path && best > 0) save_g6_atomic(best_path);

    double r_frac = avg_rdeg / (double)(n - 1);
    double b_frac = 1.0 - r_frac;
    double exp_cn[2] = { r_frac * r_frac * n, b_frac * b_frac * n };

    double w0 = w0_init;
    long step = 0, stall = 0, kicks = 0, ej_hits = 0, s2b_hits = 0, obs_hits = 0, reb_flips = 0, neut_flips = 0;
    long seam_unlock = 0;
    double next_log = t0 + 10.0;

    static Cand top_c[2][512];

    while (total_cost() > 0) {
        step++;
        if ((step & 63) == 0 && (wall_sec() - t0) >= time_limit) break;

        if ((step & 31) == 0) {
            if (!fixed_w) {
                if (cost_c[0] > 0 && cost_c[1] == 0) {
                    w0 *= 1.03; if (w0 > w0_max) w0 = w0_max;
                } else if (cost_c[1] > 0 && cost_c[0] == 0) {
                    w0 *= 0.97; if (w0 < 0.55) w0 = 0.55;
                } else if (cost_c[0] > 2 * cost_c[1]) {
                    w0 *= 1.015; if (w0 > w0_max) w0 = w0_max;
                } else if (cost_c[1] > 2 * cost_c[0]) {
                    w0 *= 0.985; if (w0 < 0.58) w0 = 0.58;
                } else {
                    w0 = 0.95 * w0 + 0.05 * w0_init;
                }
            }
            for (int c = 0; c < 2; c++)
                for (int i = 0; i < nbad[c]; i++) {
                    int e = badlist[c][i];
                    if (age[e] < 250) age[e]++;
                }
        }

        // Periodic red-degree rebalancing + neutral room-making
        if (stall > 0 && (stall % 15) == 0) {
            reb_flips += rebalance_low_rdeg(avg_rdeg, tabu, step, 6);
            if (total_cost() < best) {
                best = total_cost();
                stall = 0;
                save_best_state();
                if (best_path && best > 0) save_g6_atomic(best_path);
                fprintf(stderr, "  [REB BEST] step=%ld total=%ld (R=%ld B=%ld) %.1fs\n",
                    step, best, cost_c[0], cost_c[1], wall_sec() - t0);
                if (best == 0) break;
            }
        }

        if (stall > 0 && (stall % 30) == 0) {
            neut_flips += room_make_neutral(40, 8, tabu, step);
            if (total_cost() < best) {
                best = total_cost();
                stall = 0;
                save_best_state();
                if (best_path && best > 0) save_g6_atomic(best_path);
                fprintf(stderr, "  [NEUT BEST] step=%ld total=%ld (R=%ld B=%ld) %.1fs\n",
                    step, best, cost_c[0], cost_c[1], wall_sec() - t0);
                if (best == 0) break;
            }
        }

        long drift_cap = no_rewind ? (best * 2 + 80) : (best + (best / 2) + 35);
        int drift_triggered = (step >= seam_unlock) && (total_cost() > drift_cap);
        if (stall >= stall_kick || drift_triggered) {
            kicks++;
            if (!no_rewind && (drift_triggered || (kicks % 4 == 0 && total_cost() > best + 12))) {
                load_best_state();
                memset(tabu, 0, (size_t)MAXN * MAXN * sizeof(long));
                memset(hard_tabu, 0, (size_t)MAXN * MAXN * sizeof(long));
            } else if (no_rewind && drift_triggered) {
                load_best_state();
                memset(tabu, 0, (size_t)MAXN * MAXN * sizeof(long));
                memset(hard_tabu, 0, (size_t)MAXN * MAXN * sizeof(long));
                reb_flips += rebalance_low_rdeg(avg_rdeg, tabu, step, 14);
                neut_flips += room_make_neutral(200, 40, tabu, step);
                vertex_ruin_recreate(tabu, step);
            }
            reb_flips += rebalance_low_rdeg(avg_rdeg, tabu, step, 12);
            neut_flips += room_make_neutral(140, 28, tabu, step);

            if (seam_break && (kicks % 3 == 1) && nbad[0] > 0 && nbad[1] == 0) {
                // Hard-lock the hottest red bad edge to BLUE so the solver MUST heal blue cliques globally
                int hot_e = badlist[0][0];
                for (int i = 1; i < nbad[0]; i++) {
                    if (cnt[badlist[0][i]] > cnt[hot_e]) hot_e = badlist[0][i];
                }
                int hu = hot_e / MAXN, hv = hot_e % MAXN;
                flip(hu, hv);
                hard_tabu[hot_e] = step + 160;
                tabu[hot_e] = step + 220;
                seam_unlock = step + 180;
            } else if (kicks % 4 == 0) {
                vertex_ruin_recreate(tabu, step);
            } else {
                int k_flips = 3 + (int)(rnd() % 5);
                bounded_kick(k_flips, tabu, step);
            }
            w0 = fixed_w ? w0_init : (0.8 * w0_init + 0.5 * w0_init * rnd01());
            if (w0 > w0_max) w0 = w0_max;
            stall = 0;
            if (total_cost() < best) {
                best = total_cost();
                save_best_state();
                if (best_path && best > 0) save_g6_atomic(best_path);
            }
            continue;
        }

        // STAGE 1: Scan active violating edges
        int half_k = cand_k / 2;
        if (half_k > 96) half_k = 96;
        int ntop[2] = {0, 0};

        for (int c = 0; c < 2; c++) {
            int nb = nbad[c];
            if (nb == 0) continue;
            int c2 = 1 - c;
            int fast_color = (c == 1 && S[0] <= 5);
            int scan = (nb <= 600) ? nb : 600;
            int off = (nb <= 600) ? 0 : (int)(rnd() % nb);
            int k_lim = fast_color ? 400 : ((nbad[1 - c] == 0) ? cand_k : half_k);
            if (k_lim > 500) k_lim = 500;

            for (int i = 0; i < scan; i++) {
                int idx = off + i;
                if (idx >= nb) idx -= nb;
                int e = badlist[c][idx];
                if (hard_tabu[e] >= step) continue;
                int u = e / MAXN, v = e % MAXN;
                int de = cnt[e];
                int is_tabu = (tabu[e] >= step);
                if (is_tabu && total_cost() - de >= best) continue;

                int cn = bs_and_pop(&G[c2][u], &G[c2][v]);
                double hs = (double)de - 0.14 * ((double)cn - exp_cn[c2]) + 0.025 * (double)age[e] + 0.05 * rnd01();
                if (is_tabu) hs -= 0.5;

                int nt = ntop[c];
                if (nt < k_lim) {
                    top_c[c][nt].e = e;
                    top_c[c][nt].hscore = hs;
                    ntop[c]++;
                } else {
                    int min_i = 0;
                    double min_v = top_c[c][0].hscore;
                    for (int j = 1; j < nt; j++) {
                        if (top_c[c][j].hscore < min_v) { min_v = top_c[c][j].hscore; min_i = j; }
                    }
                    if (hs > min_v) {
                        top_c[c][min_i].e = e;
                        top_c[c][min_i].hscore = hs;
                    }
                }
            }
        }

        // Sort Stage-1 survivors descending by hscore
        for (int c = 0; c < 2; c++) {
            int nt = ntop[c];
            for (int i = 1; i < nt; i++) {
                Cand key = top_c[c][i];
                int j = i - 1;
                while (j >= 0 && top_c[c][j].hscore < key.hscore) {
                    top_c[c][j + 1] = top_c[c][j];
                    j--;
                }
                top_c[c][j + 1] = key;
            }
        }

        // STAGE 2: Exact bounded delta evaluation
        int bu = -1, bv = -1;
        double bdw = 1e30;
        long best_net = 1L << 50;
        int ties = 0;
        long cur_tot = total_cost();
        double freq_w = (stall > 60) ? 0.025 : 0.0;

        int c_order[2] = {1, 0};
        for (int ci = 0; ci < 2; ci++) {
            int c = c_order[ci];
            for (int i = 0; i < ntop[c]; i++) {
                int e = top_c[c][i].e;
                if (hard_tabu[e] >= step) continue;
                int u = e / MAXN, v = e % MAXN;
                long de = cnt[e];
                int fl = flips[e] > 24 ? 24 : flips[e];
                double bias = 0.010 * (double)age[e] - freq_w * (double)fl;
                long lim = 1L << 50;
                if (bu >= 0) {
                    double lim_d = (c == 0) ? (bdw + w0 * (double)de + bias) : ((bdw + (double)de + bias) / w0);
                    lim = (lim_d < 0.0) ? -1L : (long)floor(lim_d + 1e-6);
                }
                if (tabu[e] >= step) {
                    long asp = best - 1 - cur_tot + de;
                    if (asp < lim) lim = asp;
                }
                if (lim < 0) continue;
                long cr = would_create_bound(u, v, lim);
                if (cr > lim) continue;
                long net = cr - de;
                if (tabu[e] >= step && cur_tot + net >= best) continue;

                double dw = ((c == 0) ? ((double)cr - w0 * (double)de) : (w0 * (double)cr - (double)de)) - bias;
                if (cur_tot + net < best) dw -= 1000.0;
                if (dw < bdw - 1e-9) {
                    bdw = dw; bu = u; bv = v; best_net = net; ties = 1;
                } else if (fabs(dw - bdw) <= 1e-9 && rnd() % (++ties) == 0) {
                    bu = u; bv = v; best_net = net;
                }
            }
        }

        // Local minimum endgame weapons when close to 0
        if (best_net >= 0 && cur_tot <= 65 && (cur_tot <= 8 ? ((step & 3) == 0) : ((step & 7) == 0))) {
            if (cur_tot <= 30 && try_exact_obstruction(tabu, step)) {
                obs_hits++;
                if (total_cost() < best) {
                    best = total_cost();
                    stall = 0;
                    save_best_state();
                    if (best_path && best > 0) save_g6_atomic(best_path);
                    fprintf(stderr, "  [OBS BEST] step=%ld total=%ld (R=%ld B=%ld) bad_e=(%d,%d) %.1fs\n",
                        step, best, cost_c[0], cost_c[1], nbad[0], nbad[1], wall_sec() - t0);
                }
                continue;
            }
            if (cur_tot <= 40 && try_safe_to_bad(tabu, step)) {
                s2b_hits++;
                if (total_cost() < best) {
                    best = total_cost();
                    stall = 0;
                    save_best_state();
                    if (best_path && best > 0) save_g6_atomic(best_path);
                    fprintf(stderr, "  [S2B BEST] step=%ld total=%ld (R=%ld B=%ld) bad_e=(%d,%d) %.1fs\n",
                        step, best, cost_c[0], cost_c[1], nbad[0], nbad[1], wall_sec() - t0);
                }
                continue;
            }
            if (try_depth2_ejection(top_c, ntop, tabu, step, best)) {
                ej_hits++;
                if (total_cost() < best) {
                    best = total_cost();
                    stall = 0;
                    save_best_state();
                    if (best_path && best > 0) save_g6_atomic(best_path);
                    fprintf(stderr, "  [EJ2 BEST] step=%ld total=%ld (R=%ld B=%ld) bad_e=(%d,%d) %.1fs\n",
                        step, best, cost_c[0], cost_c[1], nbad[0], nbad[1], wall_sec() - t0);
                }
                continue;
            }
        }

        if (bu < 0) {
            int c = (nbad[0] > 0) ? 0 : 1;
            int e = badlist[c][rnd() % nbad[c]];
            bu = e / MAXN; bv = e % MAXN;
        }

        flip(bu, bv);
        int ef = E(bu, bv);
        if (flips[ef] < 60000) flips[ef]++;
        int ten_base = (cur_tot <= 20) ? (ten_cfg * 2 / 3) : ten_cfg;
        if (ten_base < 6) ten_base = 6;
        int ten_span = ten_base + 8;
        tabu[ef] = step + ten_base + (long)(rnd() % ten_span);

        if (total_cost() < best) {
            best = total_cost();
            stall = 0;
            save_best_state();
            if (best_path && best > 0) save_g6_atomic(best_path);
            for (int c = 0; c < 2; c++)
                for (int i = 0; i < nbad[c]; i++) age[badlist[c][i]] >>= 1;
            if (best <= 45 || best % 10 == 0) {
                fprintf(stderr, "  [NEW BEST] step=%ld total=%ld (R=%ld B=%ld) bad_e=(%d,%d) w0=%.2f %.1fs\n",
                    step, best, cost_c[0], cost_c[1], nbad[0], nbad[1], w0, wall_sec() - t0);
            }
        } else {
            stall++;
        }

        if ((step & 127) == 0) {
            double now = wall_sec();
            if (now >= next_log) {
                fprintf(stderr, "step=%ld (%.0f/s) cur=%ld(R=%ld,B=%ld) best=%ld w0=%.2f kicks=%ld obs=%ld ej=%ld s2b=%ld reb=%ld neut=%ld %.1fs\n",
                    step, step / (now - t0 + 1e-9), total_cost(), cost_c[0], cost_c[1], best, w0, kicks, obs_hits, ej_hits, s2b_hits, reb_flips, neut_flips, now - t0);
                next_log = now + 15.0;
            }
        }
    }

    double el = wall_sec() - t0;
    long er, eb;
    exact(&er, &eb);
    fprintf(stderr, "DONE step=%ld (%.0f/s) tracked=(%ld,%ld) exact=(%ld,%ld) best=%ld obs=%ld ej=%ld s2b=%ld reb=%ld neut=%ld time=%.2fs\n",
        step, step / (el + 1e-9), cost_c[0], cost_c[1], er, eb, best, obs_hits, ej_hits, s2b_hits, reb_flips, neut_flips, el);

    if (er == 0 && eb == 0) {
        fprintf(stderr, "SOLVED! R(%d,%d) >= %d\n", S[0], S[1], n + 1);
        if (out_path) save_g6_atomic(out_path);
        else write_g6(stdout);
    }
    return (er == 0 && eb == 0) ? 0 : 2;
}
