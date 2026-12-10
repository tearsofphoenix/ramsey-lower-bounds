// ram3.c - High-speed (s,t,n) Ramsey repair engine (n <= 512)
// Combines incremental per-edge clique counts, vertex-cloning initialization,
// weighted Metropolis-Tabu search (Cremer Alg 1), global preparation, depth-2
// ejection/risk chains, and mutation+repair (patch, rectangle, block, crossover).
//
// Red (color 0, edges in g6) avoids K_s; Blue (color 1, non-edges) avoids K_t.
// Compile: cc -O3 -o ram3 ram3.c -lm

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
static int *cnt;                // cnt[e]: forbidden cliques through edge e in its current color
static int *badpos;             // position of edge e in badlist[color(e)], or -1
static int *badlist[2];         // badlist[c][0..nbad[c]-1]
static int nbad[2];
static long cost_c[2];          // exact forbidden cliques of each color

static u64 rs = 88172645463325252ULL;
static inline u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double rnd01(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static inline void bs_clear(bs *a) { memset(a, 0, sizeof *a); }
static inline void bs_set(bs *a, int i) { a->w[i >> 6] |= 1ULL << (i & 63); }
static inline void bs_flip(bs *a, int i) { a->w[i >> 6] ^= 1ULL << (i & 63); }
static inline int bs_get(const bs *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline int bs_pop(const bs *a) {
    int c = 0;
    for (int k = 0; k < NW; k++) c += __builtin_popcountll(a->w[k]);
    return c;
}
static inline void bs_and(bs *r, const bs *a, const bs *b) {
    for (int k = 0; k < NW; k++) r->w[k] = a->w[k] & b->w[k];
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

// Fast greedy-coloring upper bound for pruning k-clique search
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
static inline int color_prune(int c, const bs *P, int need) {
    bs rem = *P;
    int colors = 0;
    while (!bs_empty(&rem)) {
        colors++;
        if (colors >= need) return 0;
        bs avail = rem;
        while (!bs_empty(&avail)) {
            int v = bs_first(&avail);
            rem.w[v >> 6] &= ~(1ULL << (v & 63));
            avail.w[v >> 6] &= ~(1ULL << (v & 63));
            for (int i = 0; i < NW; i++) avail.w[i] &= ~G[c][v].w[i];
        }
    }
    return 1;
}

// Fast exact bounded k-clique counter in P (graph c); stops once *tot > limit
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
    if (k >= 5 && rem >= k + 2 && color_prune(c, P, k)) return;
    for (int v = bs_next(P, 0); v >= 0 && rem >= k; v = bs_next(P, v + 1), rem--) {
        bs Q;
        bs_and(&Q, P, &G[c][v]);
        bs_above(&Q, v);
        if (k == 3) {
            int qr = bs_pop(&Q);
            if (qr < 2) continue;
            for (int u = bs_next(&Q, 0); u >= 0 && qr >= 2; u = bs_next(&Q, u + 1), qr--) {
                *tot += bs_and_above_pop(&Q, &G[c][u], u);
                if (*tot > limit) return;
            }
        } else {
            if (bs_pop(&Q) >= k - 1) {
                count_k_bound(c, &Q, k - 1, limit, tot);
                if (*tot > limit) return;
            }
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
static void enum_k(int c, const bs *P, int k, int depth, cb_t fn, void *ctx) {
    if (k == 0) { fn(stk, depth, ctx); return; }
    int rem = bs_pop(P);
    if (rem < k) return;
    if (k >= 5 && rem >= k + 2 && color_prune(c, P, k)) return;
    for (int v = bs_next(P, 0); v >= 0 && rem >= k; v = bs_next(P, v + 1), rem--) {
        bs Q;
        bs_and(&Q, P, &G[c][v]);
        bs_above(&Q, v);
        if (k > 1 && bs_pop(&Q) < k - 1) continue;
        stk[depth] = v;
        enum_k(c, &Q, k - 1, depth + 1, fn, ctx);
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

static inline long would_create(int u, int v) {
    return would_create_bound(u, v, 1L << 60);
}

typedef struct { int pick[64]; int k; long seen; } pick_ctx;
static void pick_cb(int *vs, int k, void *vctx) {
    pick_ctx *p = (pick_ctx *)vctx;
    p->seen++;
    if (rnd() % p->seen == 0) {
        p->k = k;
        memcpy(p->pick, vs, (size_t)k * sizeof(int));
    }
}

// Collect edges of cliques that flipping (u,v) would create
#define MAX_PREP_EDGES 4096
typedef struct {
    int u, v;
    int edges[MAX_PREP_EDGES];
    int ne;
    int max_cliques;
    int seen;
} prep_ctx;

static void prep_cb(int *vs, int k, void *vctx) {
    prep_ctx *p = (prep_ctx *)vctx;
    if (p->seen >= p->max_cliques) return;
    p->seen++;
    int a[64]; int m = 0;
    a[m++] = p->u; a[m++] = p->v;
    for (int i = 0; i < k; i++) a[m++] = vs[i];
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if (i == 0 && j == 1) continue;
            if (p->ne < MAX_PREP_EDGES) p->edges[p->ne++] = E(a[i], a[j]);
        }
    }
}

static int read_g6_into(const char *s, bs g0[MAXN]) {
    int p, m;
    if (s[0] == 126) {
        m = ((s[1] - 63) << 12) | ((s[2] - 63) << 6) | (s[3] - 63);
        p = 4;
    } else {
        m = s[0] - 63;
        p = 1;
    }
    for (int i = 0; i < MAXN; i++) bs_clear(&g0[i]);
    int k = 0, cur = 0;
    for (int j = 1; j < m; j++) {
        for (int i = 0; i < j; i++) {
            if (!k) { cur = s[p++] - 63; k = 6; }
            k--;
            if ((cur >> k) & 1) { bs_set(&g0[i], j); bs_set(&g0[j], i); }
        }
    }
    return m;
}

static int read_g6(const char *s) {
    int m = read_g6_into(s, G[0]);
    n = m;
    NW = (n + 63) / 64;
    return m;
}

static void make_blue(void) {
    for (int u = 0; u < n; u++) {
        bs_clear(&G[1][u]);
        for (int v = 0; v < n; v++)
            if (v != u && !bs_get(&G[0][u], v)) bs_set(&G[1][u], v);
    }
}

static void write_g6(FILE *f) {
    if (n < 63) fputc(n + 63, f);
    else {
        fputc(126, f);
        fputc(((n >> 12) & 63) + 63, f);
        fputc(((n >> 6) & 63) + 63, f);
        fputc((n & 63) + 63, f);
    }
    int bits = 0, k = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            bits = (bits << 1) | bs_get(&G[0][i], j);
            if (++k == 6) { fputc(bits + 63, f); bits = 0; k = 0; }
        }
    }
    if (k) { bits <<= (6 - k); fputc(bits + 63, f); }
    fputc('\n', f);
    fflush(f);
}

static void save_g6_atomic(const char *path) {
    if (!path) return;
    char tmp[1024];
    snprintf(tmp, sizeof tmp, "%s.tmp.%llu", path, (unsigned long long)(rnd() & 0xFFFFFFULL));
    FILE *o = fopen(tmp, "w");
    if (!o) return;
    write_g6(o);
    fclose(o);
    rename(tmp, path);
}

static void exact(long *r, long *b) {
    bs all;
    bs_clear(&all);
    for (int i = 0; i < n; i++) bs_set(&all, i);
    *r = count_k(0, &all, S[0]);
    *b = count_k(1, &all, S[1]);
}

static void rebuild_counts(void) {
    memset(cnt, 0, (size_t)MAXN * MAXN * sizeof(int));
    for (size_t i = 0; i < (size_t)MAXN * MAXN; i++) badpos[i] = -1;
    nbad[0] = nbad[1] = 0;
    long sum_c[2] = {0, 0};
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            int c = color(u, v);
            bs P;
            bs_and(&P, &G[c][u], &G[c][v]);
            long k = count_k(c, &P, S[c] - 2);
            int e = E(u, v);
            cnt[e] = (int)k;
            bad_update(c, e);
            sum_c[c] += k;
        }
    }
    // Each K_s has s*(s-1)/2 edges, so sum_c[c] / (S[c]*(S[c]-1)/2) == exact count!
    cost_c[0] = sum_c[0] / (S[0] * (S[0] - 1) / 2);
    cost_c[1] = sum_c[1] / (S[1] * (S[1] - 1) / 2);
}

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

// Compute minimum breaking cost among sampled/all conflict edges
static long min_breaking_edge(int *out_u, int *out_v, double w0) {
    long best_net = 1L << 60;
    double best_w = 1e30;
    int bu = -1, bv = -1;
    for (int c = 0; c < 2; c++) {
        int nb = nbad[c];
        int lim = nb < 64 ? nb : 64;
        for (int i = 0; i < lim; i++) {
            int idx = (nb <= 64) ? i : (int)(rnd() % nb);
            int e = badlist[c][idx];
            int u = e / MAXN, v = e % MAXN;
            long cr = would_create(u, v);
            long de = cnt[e];
            long net = cr - de;
            double dw = (c == 0) ? (cr - w0 * de) : (w0 * cr - de);
            if (net < best_net || (net == best_net && dw < best_w)) {
                best_net = net;
                best_w = dw;
                bu = u; bv = v;
            }
        }
    }
    if (out_u) *out_u = bu;
    if (out_v) *out_v = bv;
    return best_net;
}

// Cremer Section 3.2: Global preparation trying to lower breaking cost of cheapest bad edge
static int global_prepare(double w0, int max_steps) {
    int u, v;
    long cur_net = min_breaking_edge(&u, &v, w0);
    if (u < 0) return 0;
    if (cur_net <= 0) {
        flip(u, v);
        return 1;
    }
    int made = 0;
    for (int ps = 0; ps < max_steps; ps++) {
        int c = color(u, v), c2 = 1 - c;
        bs P;
        bs_and(&P, &G[c2][u], &G[c2][v]);
        prep_ctx pc;
        pc.u = u; pc.v = v; pc.ne = 0; pc.max_cliques = 48; pc.seen = 0;
        enum_k(c2, &P, S[c2] - 2, 0, prep_cb, &pc);
        if (pc.ne == 0) break;
        // Deduplicate & shuffle a subset of edges in the prospective cliques
        int best_e = -1;
        long best_new_net = cur_net;
        int ties = 0;
        int tries = pc.ne < 120 ? pc.ne : 120;
        for (int t = 0; t < tries; t++) {
            int e = pc.edges[(pc.ne <= 120) ? t : (int)(rnd() % pc.ne)];
            int a = e / MAXN, b = e % MAXN;
            if (color(a, b) != c2) continue;
            // Check if flipping (a,b) preserves or reduces total conflicts
            long cr_ab = would_create(a, b);
            long de_ab = cnt[e];
            if (cr_ab > de_ab) continue; // only zero-cost or improving preparation flips!
            // If it directly improves total cost, take it immediately!
            if (cr_ab < de_ab) {
                flip(a, b);
                return 1;
            }
            // Temporarily flip (a,b) and see if breaking cost of (u,v) dropped!
            flip(a, b);
            long new_net = would_create(u, v) - cnt[E(u, v)];
            flip(a, b);
            if (new_net < best_new_net) {
                best_new_net = new_net;
                best_e = e;
                ties = 1;
            } else if (new_net == best_new_net && new_net < cur_net && rnd() % (++ties) == 0) {
                best_e = e;
            } else if (best_e < 0 && new_net == cur_net && rnd() % 6 == 0) {
                best_e = e;
            }
        }
        if (best_e < 0) break;
        flip(best_e / MAXN, best_e % MAXN);
        made++;
        cur_net = would_create(u, v) - cnt[E(u, v)];
        if (cur_net <= 0) {
            flip(u, v);
            return made + 1;
        }
    }
    return made;
}

// Depth-2 ejection chain: flip a bad edge e1, then flip an edge e2 in a newly created clique;
// commit if net total cost strictly decreases!
static int ejection_chain2(void) {
    long start_cost = total_cost();
    int c = (nbad[0] > 0 && nbad[1] > 0) ? (int)(rnd() & 1) : (nbad[0] > 0 ? 0 : 1);
    if (nbad[c] == 0) return 0;
    int e0 = badlist[c][rnd() % nbad[c]];
    int u0 = e0 / MAXN, v0 = e0 % MAXN;
    bs P;
    bs_and(&P, &G[c][u0], &G[c][v0]);
    pick_ctx pc = {.k = 0, .seen = 0};
    enum_k(c, &P, S[c] - 2, 0, pick_cb, &pc);
    int Q[64]; int m = 0;
    Q[m++] = u0; Q[m++] = v0;
    for (int i = 0; i < pc.k; i++) Q[m++] = pc.pick[i];

    // Find top-3 edges in Q with lowest breaking cost
    int cand_e[3] = {-1, -1, -1};
    long cand_d[3] = {1L << 60, 1L << 60, 1L << 60};
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            int u = Q[i], v = Q[j], e = E(u, v);
            long d = would_create(u, v) - cnt[e];
            if (d < 0) { flip(u, v); return 1; }
            for (int r = 0; r < 3; r++) {
                if (d < cand_d[r]) {
                    for (int k = 2; k > r; k--) { cand_d[k] = cand_d[k - 1]; cand_e[k] = cand_e[k - 1]; }
                    cand_d[r] = d; cand_e[r] = e;
                    break;
                }
            }
        }
    }

    for (int r = 0; r < 3 && cand_e[r] >= 0 && cand_d[r] <= 6; r++) {
        int u1 = cand_e[r] / MAXN, v1 = cand_e[r] % MAXN;
        int c2 = 1 - color(u1, v1);
        flip(u1, v1);
        if (total_cost() < start_cost) return 1;
        // Collect edges inside newly created cliques through (u1,v1) in color c2
        bs P2;
        bs_and(&P2, &G[c2][u1], &G[c2][v1]);
        prep_ctx pr;
        pr.u = u1; pr.v = v1; pr.ne = 0; pr.max_cliques = 16; pr.seen = 0;
        enum_k(c2, &P2, S[c2] - 2, 0, prep_cb, &pr);
        int win = 0;
        int lim = pr.ne < 80 ? pr.ne : 80;
        for (int t = 0; t < lim; t++) {
            int e2 = pr.edges[(pr.ne <= 80) ? t : (int)(rnd() % pr.ne)];
            int a = e2 / MAXN, b = e2 % MAXN;
            if (color(a, b) != c2) continue;
            long d2 = would_create(a, b) - cnt[e2];
            if (total_cost() + d2 < start_cost) {
                flip(a, b);
                win = 1;
                break;
            }
        }
        if (win) return 1;
        flip(u1, v1); // revert
    }
    return 0;
}

static void add_cloned_vertex(int v0, int twin_color) {
    int vn = n++;
    NW = (n + 63) / 64;
    bs_clear(&G[0][vn]);
    bs_clear(&G[1][vn]);
    for (int u = 0; u < vn; u++) {
        int col = (u == v0) ? twin_color : color(v0, u);
        if (col == 0) {
            bs_set(&G[0][u], vn);
            bs_set(&G[0][vn], u);
        } else {
            bs_set(&G[1][u], vn);
            bs_set(&G[1][vn], u);
        }
    }
}

static void add_random_vertex(void) {
    // Match current red edge density
    long red_e = 0;
    for (int u = 0; u < n; u++) red_e += bs_pop(&G[0][u]);
    double p_red = (double)red_e / ((double)n * (n - 1));
    int vn = n++;
    NW = (n + 63) / 64;
    bs_clear(&G[0][vn]);
    bs_clear(&G[1][vn]);
    for (int u = 0; u < vn; u++) {
        if (rnd01() < p_red) {
            bs_set(&G[0][u], vn);
            bs_set(&G[0][vn], u);
        } else {
            bs_set(&G[1][u], vn);
            bs_set(&G[1][vn], u);
        }
    }
}

static void apply_mutation(const char *mut, const char *donor_path) {
    if (!mut || !strcmp(mut, "none")) return;
    if (!strcmp(mut, "patch")) {
        // Pick a vertex in a bad edge and flip 4..8 random pairs in a local set of 6..8 vertices
        int c = nbad[0] > 0 ? 0 : (nbad[1] > 0 ? 1 : -1);
        int center = (c >= 0) ? (badlist[c][rnd() % nbad[c]] / MAXN) : (int)(rnd() % n);
        int sv[8]; int m = 0;
        sv[m++] = center;
        while (m < 8) {
            int v = (int)(rnd() % n);
            int dup = 0;
            for (int i = 0; i < m; i++) if (sv[i] == v) dup = 1;
            if (!dup) sv[m++] = v;
        }
        int nflips = 4 + (int)(rnd() % 6);
        for (int f = 0; f < nflips; f++) {
            int i = (int)(rnd() % m), j = (int)(rnd() % m);
            if (i != j) flip(sv[i], sv[j]);
        }
        fprintf(stderr, "mutation=patch(%d flips) cost=%ld\n", nflips, total_cost());
    } else if (!strcmp(mut, "rect")) {
        // Degree-preserving 2-switch (rectangle): red ab,cd and blue ac,bd -> flip all 4
        int done = 0;
        for (int tries = 0; tries < 5000 && done < 4; tries++) {
            int c = nbad[0] > 0 ? 0 : (nbad[1] > 0 ? 1 : -1);
            int a = (c >= 0 && tries < 1000) ? (badlist[c][rnd() % nbad[c]] / MAXN) : (int)(rnd() % n);
            int b = (int)(rnd() % n), cc = (int)(rnd() % n), d = (int)(rnd() % n);
            if (a == b || a == cc || a == d || b == cc || b == d || cc == d) continue;
            if (color(a, b) == 0 && color(cc, d) == 0 && color(a, cc) == 1 && color(b, d) == 1) {
                flip(a, b); flip(cc, d); flip(a, cc); flip(b, d);
                done++;
            }
        }
        fprintf(stderr, "mutation=rect(%d) cost=%ld\n", done, total_cost());
    } else if (!strcmp(mut, "block")) {
        // Exchange adjacencies of two vertices to a subset of 6..14 vertices
        int c = nbad[0] > 0 ? 0 : (nbad[1] > 0 ? 1 : -1);
        int u = (c >= 0) ? (badlist[c][rnd() % nbad[c]] / MAXN) : (int)(rnd() % n);
        int v = (int)(rnd() % n);
        while (v == u) v = (int)(rnd() % n);
        int k = 6 + (int)(rnd() % 10);
        int swapped = 0;
        for (int i = 0; i < k; i++) {
            int w = (int)(rnd() % n);
            if (w == u || w == v) continue;
            if (color(u, w) != color(v, w)) {
                flip(u, w);
                flip(v, w);
                swapped++;
            }
        }
        fprintf(stderr, "mutation=block(u=%d,v=%d,swapped=%d) cost=%ld\n", u, v, swapped, total_cost());
    } else if (!strcmp(mut, "crossover") && donor_path) {
        static char dline[300000];
        static bs D0[MAXN];
        FILE *df = fopen(donor_path, "r");
        if (df && fgets(dline, sizeof dline, df)) {
            fclose(df);
            dline[strcspn(dline, "\r\n")] = 0;
            int dn = read_g6_into(dline, D0);
            if (dn == n) {
                int c = nbad[0] > 0 ? 0 : (nbad[1] > 0 ? 1 : -1);
                int center = (c >= 0) ? (badlist[c][rnd() % nbad[c]] / MAXN) : (int)(rnd() % n);
                int sv[8]; int m = 0;
                sv[m++] = center;
                while (m < 8) {
                    int v = (int)(rnd() % n);
                    int dup = 0;
                    for (int i = 0; i < m; i++) if (sv[i] == v) dup = 1;
                    if (!dup) sv[m++] = v;
                }
                int max_copy = 12 + (int)(rnd() % 25);
                int copied = 0;
                for (int i = 0; i < m && copied < max_copy; i++) {
                    int u = sv[i];
                    for (int t = 0; t < 40 && copied < max_copy; t++) {
                        int v = (int)(rnd() % n);
                        if (v == u) continue;
                        int dcol = bs_get(&D0[u], v) ? 0 : 1;
                        if (color(u, v) != dcol) {
                            flip(u, v);
                            copied++;
                        }
                    }
                }
                fprintf(stderr, "mutation=crossover(copied=%d) cost=%ld\n", copied, total_cost());
            }
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr,
            "Usage:\n"
            "  ram3 check s t file.g6\n"
            "  ram3 cloneinfo s t file.g6\n"
            "  ram3 repair s t seed time_sec start.g6 [--init clone_best|clone_red|clone_blue|clone_v V C|rand|none]\n"
            "       [--maxsteps N] [--out sol.g6] [--best best.g6] [--mutate patch|rect|block|crossover] [--donor d.g6]\n"
            "       [--stall K] [--prep 0|1]\n");
        return 1;
    }
    S[0] = atoi(argv[2]);
    S[1] = atoi(argv[3]);
    static char line[300000];

    if (!strcmp(argv[1], "check")) {
        FILE *f = fopen(argv[4], "r");
        if (!f) { perror("open"); return 1; }
        while (fgets(line, sizeof line, f)) {
            line[strcspn(line, "\r\n")] = 0;
            if (!line[0]) continue;
            read_g6(line); make_blue();
            long r, b; exact(&r, &b);
            printf("n=%d red_K%d=%ld blue_K%d=%ld\n", n, S[0], r, S[1], b);
        }
        fclose(f);
        return 0;
    }

    if (!strcmp(argv[1], "cloneinfo")) {
        FILE *f = fopen(argv[4], "r");
        if (!f || !fgets(line, sizeof line, f)) { perror("open"); return 1; }
        fclose(f);
        line[strcspn(line, "\r\n")] = 0;
        read_g6(line); make_blue();
        long min_r = 1L << 60, max_r = -1, min_b = 1L << 60, max_b = -1;
        int brv = -1, bbv = -1;
        for (int v = 0; v < n; v++) {
            long kr = count_k(0, &G[0][v], S[0] - 2);
            long kb = count_k(1, &G[1][v], S[1] - 2);
            if (kr < min_r) { min_r = kr; brv = v; }
            if (kr > max_r) max_r = kr;
            if (kb < min_b) { min_b = kb; bbv = v; }
            if (kb > max_b) max_b = kb;
        }
        printf("n=%d -> %d | clone_red: min=%ld (v=%d, rdeg=%d) max=%ld | clone_blue: min=%ld (v=%d, bdeg=%d) max=%ld\n",
            n, n + 1, min_r, brv, bs_pop(&G[0][brv]), max_r, min_b, bbv, bs_pop(&G[1][bbv]), max_b);
        return 0;
    }

    if (strcmp(argv[1], "repair") != 0 || argc < 7) {
        fprintf(stderr, "invalid args\n");
        return 1;
    }

    uint64_t seed = strtoull(argv[4], NULL, 10);
    rs = seed * 0x9E3779B97F4A7C15ULL + 0xBF58476D1CE4E5B9ULL;
    if (rs == 0) rs = 1;
    double time_limit = atof(argv[5]);
    const char *start_path = argv[6];

    const char *init_mode = "clone_best";
    int clone_v = -1, clone_c = 0;
    long maxsteps = 1000000000L;
    const char *out_path = NULL;
    const char *best_path = NULL;
    const char *mut_mode = "none";
    const char *donor_path = NULL;
    long stall_thresh = 1000;
    int use_prep = 1;
    int sample_edges = 10;
    double w0_override = -1.0;

    for (int i = 7; i < argc; i++) {
        if (!strcmp(argv[i], "--init") && i + 1 < argc) {
            init_mode = argv[++i];
            if (!strcmp(init_mode, "clone_v") && i + 2 < argc) {
                clone_v = atoi(argv[++i]);
                clone_c = atoi(argv[++i]);
            }
        } else if (!strcmp(argv[i], "--maxsteps") && i + 1 < argc) maxsteps = atol(argv[++i]);
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) out_path = argv[++i];
        else if (!strcmp(argv[i], "--best") && i + 1 < argc) best_path = argv[++i];
        else if (!strcmp(argv[i], "--mutate") && i + 1 < argc) mut_mode = argv[++i];
        else if (!strcmp(argv[i], "--donor") && i + 1 < argc) donor_path = argv[++i];
        else if (!strcmp(argv[i], "--stall") && i + 1 < argc) stall_thresh = atol(argv[++i]);
        else if (!strcmp(argv[i], "--prep") && i + 1 < argc) use_prep = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--sample") && i + 1 < argc) sample_edges = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--w0") && i + 1 < argc) w0_override = atof(argv[++i]);
    }

    FILE *f = fopen(start_path, "r");
    if (!f || !fgets(line, sizeof line, f)) { perror("open start"); return 1; }
    fclose(f);
    line[strcspn(line, "\r\n")] = 0;
    read_g6(line);
    make_blue();

    int added = 0;
    if (!strcmp(init_mode, "clone_best") || !strcmp(init_mode, "clone_red") || !strcmp(init_mode, "clone_blue")) {
        int allow_r = strcmp(init_mode, "clone_blue") != 0;
        int allow_b = strcmp(init_mode, "clone_red") != 0;
        // Find top candidates
        long best_k = 1L << 60;
        int cand_v[MAXN * 2], cand_c[MAXN * 2], nc = 0;
        long vals[MAXN * 2];
        for (int v = 0; v < n; v++) {
            if (allow_r) {
                long kr = count_k(0, &G[0][v], S[0] - 2);
                cand_v[nc] = v; cand_c[nc] = 0; vals[nc] = kr; nc++;
                if (kr < best_k) best_k = kr;
            }
            if (allow_b) {
                long kb = count_k(1, &G[1][v], S[1] - 2);
                cand_v[nc] = v; cand_c[nc] = 1; vals[nc] = kb; nc++;
                if (kb < best_k) best_k = kb;
            }
        }
        // Pick uniformly among candidates within 1.15x of best_k (for diversity across seeds)
        int top_idx[MAXN * 2], nt = 0;
        long cap = best_k + best_k / 7 + 2;
        for (int i = 0; i < nc; i++) if (vals[i] <= cap) top_idx[nt++] = i;
        int pick = top_idx[rnd() % nt];
        add_cloned_vertex(cand_v[pick], cand_c[pick]);
        added = 1;
        fprintf(stderr, "init=%s cloned v=%d twin_color=%d (est_conflicts=%ld, pool=%d)\n",
            init_mode, cand_v[pick], cand_c[pick], vals[pick], nt);
    } else if (!strcmp(init_mode, "clone_v")) {
        add_cloned_vertex(clone_v % n, clone_c & 1);
        added = 1;
        fprintf(stderr, "init=clone_v v=%d twin_color=%d\n", clone_v % n, clone_c & 1);
    } else if (!strcmp(init_mode, "rand")) {
        add_random_vertex();
        added = 1;
        fprintf(stderr, "init=rand\n");
    }

    cnt = (int *)calloc((size_t)MAXN * MAXN, sizeof(int));
    badpos = (int *)malloc((size_t)MAXN * MAXN * sizeof(int));
    badlist[0] = (int *)malloc((size_t)MAXN * MAXN * sizeof(int));
    badlist[1] = (int *)malloc((size_t)MAXN * MAXN * sizeof(int));
    long *tabu = (long *)calloc((size_t)MAXN * MAXN, sizeof(long));

    double t0 = wall_sec();
    rebuild_counts();
    fprintf(stderr, "n=%d start: red_K%d=%ld blue_K%d=%ld total=%ld bad_e=(%d,%d)\n",
        n, S[0], cost_c[0], S[1], cost_c[1], total_cost(), nbad[0], nbad[1]);

    // Phase 1: quick greedy descent on new vertex's edges if added
    if (added) {
        int vn = n - 1;
        for (int pass = 0; pass < 30; pass++) {
            int improved = 0;
            for (int u = 0; u < vn; u++) {
                int e = E(u, vn);
                long cr = would_create_bound(u, vn, cnt[e]);
                long d = cr - cnt[e];
                if (d < 0 || (d == 0 && rnd() % 4 == 0)) {
                    flip(u, vn);
                    if (d < 0) improved = 1;
                }
            }
            if (!improved) break;
        }
        fprintf(stderr, "after new-vertex descent: red=%ld blue=%ld total=%ld bad_e=(%d,%d)\n",
            cost_c[0], cost_c[1], total_cost(), nbad[0], nbad[1]);
    }

    apply_mutation(mut_mode, donor_path);

    double base_w0 = (w0_override > 0.0) ? w0_override : (((double)S[1] * S[1]) / ((double)S[0] * S[0]));
    double w0 = base_w0;
    long best = total_cost();
    if (best_path && best > 0) save_g6_atomic(best_path);

    long stall = 0;
    long kicks = 0;
    long step = 0;
    double next_log = t0 + 10.0;

    for (step = 1; step <= maxsteps && total_cost() > 0; step++) {
        if ((step & 63) == 0 && (wall_sec() - t0) >= time_limit) break;

        // Adaptive w0 when stuck in a one-sided plateau (e.g., R>0, B=0)
        if (stall > 0 && (stall % 150) == 0) {
            if (cost_c[1] == 0 && cost_c[0] > 0 && w0 < base_w0 * 24.0) w0 *= 1.5;
            else if (cost_c[0] == 0 && cost_c[1] > 0 && w0 > base_w0 / 24.0) w0 /= 1.5;
        }

        // Stall kick (Cremer Alg 1 lines 2-4)
        if (stall > stall_thresh) {
            int kflips = 3 + (int)(rnd() % 8);
            for (int kf = 0; kf < kflips && total_cost() > 0; kf++) {
                int kc = (nbad[0] > 0 && nbad[1] > 0) ? (int)(rnd() & 1) : (nbad[0] > 0 ? 0 : 1);
                if (nbad[kc] == 0) break;
                int ke = badlist[kc][rnd() % nbad[kc]];
                flip(ke / MAXN, ke % MAXN);
            }
            memset(tabu, 0, (size_t)MAXN * MAXN * sizeof(long));
            stall = 0;
            kicks++;
            double u_rand = (rnd01() * 2.0) - 0.8;
            w0 = base_w0 * exp(u_rand);
            continue;
        }

        // Periodic preparation & depth-2 ejection chains when near 0
        if (use_prep && total_cost() <= 50) {
            if ((step % 400) == 0) {
                global_prepare(w0, 8);
                if (total_cost() < best) {
                    best = total_cost();
                    stall = 0;
                    if (best_path && best > 0) save_g6_atomic(best_path);
                    fprintf(stderr, "  [NEW BEST prep] step=%ld total=%ld (R=%ld B=%ld) %.1fs\n",
                        step, best, cost_c[0], cost_c[1], wall_sec() - t0);
                }
                if (total_cost() == 0) break;
            }
            if (total_cost() <= 25 && (step % 150) == 0) {
                if (ejection_chain2() && total_cost() < best) {
                    best = total_cost();
                    stall = 0;
                    if (best_path && best > 0) save_g6_atomic(best_path);
                    fprintf(stderr, "  [NEW BEST eject] step=%ld total=%ld (R=%ld B=%ld) %.1fs\n",
                        step, best, cost_c[0], cost_c[1], wall_sec() - t0);
                }
                if (total_cost() == 0) break;
            }
        }

        // Choose color c proportional to w_c * cost_c[c]
        int c;
        if (nbad[0] == 0) c = 1;
        else if (nbad[1] == 0) c = 0;
        else {
            double wr = w0 * (double)cost_c[0];
            double wb = (double)cost_c[1];
            c = (rnd01() * (wr + wb) < wr) ? 0 : 1;
        }

        int e0 = badlist[c][rnd() % nbad[c]];
        int u0 = e0 / MAXN, v0 = e0 % MAXN;
        bs P;
        bs_and(&P, &G[c][u0], &G[c][v0]);
        pick_ctx pc = {.k = 0, .seen = 0};
        enum_k(c, &P, S[c] - 2, 0, pick_cb, &pc);

        int Q[64]; int m = 0;
        Q[m++] = u0; Q[m++] = v0;
        for (int i = 0; i < pc.k; i++) Q[m++] = pc.pick[i];

        // Build candidate edge list of Q, shuffle, evaluate up to sample_edges with bounded counting
        int eu[256], ev[256], ne = 0;
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++) { eu[ne] = Q[i]; ev[ne] = Q[j]; ne++; }
        int eval_n = (sample_edges > 0 && sample_edges < ne) ? sample_edges : ne;
        for (int i = 0; i < eval_n; i++) {
            int j = i + (int)(rnd() % (ne - i));
            int tu = eu[i], tv = ev[i];
            eu[i] = eu[j]; ev[i] = ev[j];
            eu[j] = tu; ev[j] = tv;
        }

        int bu = -1, bv = -1;
        double bdw = 1e30;
        int ties = 0;
        long cur_tot = total_cost();

        for (int idx = 0; idx < eval_n; idx++) {
            int u = eu[idx], v = ev[idx], e = E(u, v);
            long de = cnt[e];
            // Compute exact upper bound on cr needed to beat or tie bdw (and check aspiration if tabu)
            long lim = 1L << 50;
            if (bu >= 0) {
                double lim_d = (c == 0) ? (bdw + w0 * (double)de) : ((bdw + (double)de) / w0);
                lim = (lim_d < 0.0) ? -1L : (long)floor(lim_d + 1e-6);
            }
            if (tabu[e] >= step) {
                // Aspiration only if cur_tot + cr - de < best => cr <= best - 1 - cur_tot + de
                long asp = best - 1 - cur_tot + de;
                if (asp < lim) lim = asp;
            }
            if (lim < 0) continue;
            long cr = would_create_bound(u, v, lim);
            if (cr > lim) continue;
            long net = cr - de;
            if (tabu[e] >= step && cur_tot + net >= best) continue;
            double dw = (c == 0) ? (cr - w0 * de) : (w0 * cr - de);
            if (dw < bdw - 1e-9) {
                bdw = dw; bu = u; bv = v; ties = 1;
            } else if (fabs(dw - bdw) <= 1e-9 && rnd() % (++ties) == 0) {
                bu = u; bv = v;
            }
        }

        if (bu < 0) {
            stall++;
            continue;
        }

        double T = 0.25 + ((stall / 40.0) < 20.0 ? (stall / 40.0) : 20.0);
        if (bdw <= 0.0 || rnd01() < exp(-bdw / T)) {
            flip(bu, bv);
            tabu[E(bu, bv)] = step + 5 + (long)(rnd() % 15);
            if (total_cost() < best) {
                best = total_cost();
                stall = 0;
                if (best_path && best > 0) save_g6_atomic(best_path);
                if (best <= 30 || best % 10 == 0) {
                    fprintf(stderr, "  [NEW BEST] step=%ld total=%ld (R=%ld B=%ld) bad_e=(%d,%d) %.1fs\n",
                        step, best, cost_c[0], cost_c[1], nbad[0], nbad[1], wall_sec() - t0);
                }
            } else {
                stall++;
            }
        } else {
            stall++;
        }

        if ((step & 255) == 0) {
            double now = wall_sec();
            if (now >= next_log) {
                long mb = (total_cost() <= 100) ? min_breaking_edge(NULL, NULL, w0) : -999;
                fprintf(stderr, "step=%ld (%.0f/s) cur=%ld(R=%ld,B=%ld) best=%ld w0=%.2f min_brk=%ld kicks=%ld %.1fs\n",
                    step, step / (now - t0 + 1e-9), total_cost(), cost_c[0], cost_c[1], best, w0, mb, kicks, now - t0);
                next_log = now + 15.0;
            }
        }
    }

    long r, b;
    exact(&r, &b);
    double elapsed = wall_sec() - t0;
    fprintf(stderr, "DONE step=%ld (%.0f/s) tracked=(%ld,%ld) exact=(%ld,%ld) best=%ld time=%.2fs\n",
        step, step / (elapsed + 1e-9), cost_c[0], cost_c[1], r, b, best, elapsed);
    if (r != cost_c[0] || b != cost_c[1]) {
        fprintf(stderr, "BUG: tracked cost mismatch! tracked=(%ld,%ld) exact=(%ld,%ld)\n", cost_c[0], cost_c[1], r, b);
        return 2;
    }
    if (r == 0 && b == 0) {
        fprintf(stderr, "!!! SOLVED R(%d,%d) >= %d (n=%d) !!!\n", S[0], S[1], n + 1, n);
        if (out_path) save_g6_atomic(out_path);
        write_g6(stdout);
    }
    return 0;
}
