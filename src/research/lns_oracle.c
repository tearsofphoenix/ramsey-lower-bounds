// lns_oracle.c — Fast BBMC C Oracle for Vertex-LNS CEGAR SAT (n <= 512)
// Given a graph G on n vertices and a list of k "free" vertices F,
// finds red K_s and blue K_t cliques intersecting F (prioritizing shortest clauses = fewest edges inside F!).
// Compile: cc -O3 -shared -fPIC -Wall -o liblns_oracle.dylib lns_oracle.c

#include <stdint.h>
#include <string.h>
#include <stdlib.h>

#define W 8
#define MAXN (64 * W)
typedef uint64_t u64;
typedef struct { u64 w[W]; } bs;

static int N, NW, S0, S1;
static bs G[2][MAXN];
static int is_free[MAXN];

static inline void bs_clear(bs *a) { memset(a, 0, sizeof *a); }
static inline void bs_set(bs *a, int i) { a->w[i >> 6] |= 1ULL << (i & 63); }
static inline void bs_clr(bs *a, int i) { a->w[i >> 6] &= ~(1ULL << (i & 63)); }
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
static inline int bs_pop(const bs *a) {
    int c = 0;
    for (int k = 0; k < NW; k++) c += __builtin_popcountll(a->w[k]);
    return c;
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

typedef struct {
    int *out;      // flattened [k_size * max_cliques]
    int k_size;
    int max_cliques;
    int found;
} FindCtx;

static int stk[64];

static void emit_clique(FindCtx *ctx, int depth) {
    if (ctx->found >= ctx->max_cliques) return;
    int *dst = ctx->out + ctx->found * ctx->k_size;
    for (int i = 0; i < depth; i++) dst[i] = stk[i];
    ctx->found++;
}

static void find_k_bbmc(int c, const bs *P, int k, int depth, FindCtx *ctx) {
    if (ctx->found >= ctx->max_cliques) return;
    if (k == 0) { emit_clique(ctx, depth); return; }
    int rem = bs_pop(P);
    if (rem < k) return;
    if (k == 1) {
        for (int v = bs_next(P, 0); v >= 0 && ctx->found < ctx->max_cliques; v = bs_next(P, v + 1)) {
            stk[depth] = v;
            emit_clique(ctx, depth + 1);
        }
        return;
    }
    if (k <= 3) {
        for (int v = bs_next(P, 0); v >= 0 && rem >= k && ctx->found < ctx->max_cliques; v = bs_next(P, v + 1), rem--) {
            bs Q;
            bs_and(&Q, P, &G[c][v]);
            bs_above(&Q, v);
            if (bs_pop(&Q) < k - 1) continue;
            stk[depth] = v;
            find_k_bbmc(c, &Q, k - 1, depth + 1, ctx);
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
    for (int i = m - 1; i >= 0 && ctx->found < ctx->max_cliques; i--) {
        if (col[i] < k) break;
        int v = order[i];
        bs_clr(&sub, v);
        bs Q;
        bs_and(&Q, &sub, &G[c][v]);
        if (bs_pop(&Q) >= k - 1) {
            stk[depth] = v;
            find_k_bbmc(c, &Q, k - 1, depth + 1, ctx);
        }
    }
}

// Initialize graph from upper-triangular byte array (or full n*n byte matrix, 1=red, 0=blue)
void lns_set_graph(int n, int s, int t, const uint8_t *adj_flat, const int *free_verts, int nfree) {
    N = n; NW = (n + 63) >> 6; S0 = s; S1 = t;
    memset(is_free, 0, sizeof(is_free));
    for (int i = 0; i < nfree; i++) is_free[free_verts[i]] = 1;
    for (int u = 0; u < n; u++) {
        bs_clear(&G[0][u]);
        bs_clear(&G[1][u]);
        const uint8_t *row = adj_flat + u * n;
        for (int v = 0; v < n; v++) {
            if (u == v) continue;
            if (row[v]) bs_set(&G[0][u], v);
            else bs_set(&G[1][u], v);
        }
    }
}

// Update only free edges: arrays u_arr, v_arr, c_arr (1=red, 0=blue) of length m
void lns_update_edges(const int *u_arr, const int *v_arr, const uint8_t *c_arr, int m) {
    for (int i = 0; i < m; i++) {
        int u = u_arr[i], v = v_arr[i];
        if (c_arr[i]) {
            bs_set(&G[0][u], v); bs_set(&G[0][v], u);
            bs_clr(&G[1][u], v); bs_clr(&G[1][v], u);
        } else {
            bs_clr(&G[0][u], v); bs_clr(&G[0][v], u);
            bs_set(&G[1][u], v); bs_set(&G[1][v], u);
        }
    }
}

// Find cliques of color c (0=red S0, 1=blue S1) that contain AT LEAST ONE vertex in free_verts[0..nfree-1].
// Phase 1: cliques containing EXACTLY 1 free vertex (shortest possible clauses! only fixed neighbors!)
// Phase 2: cliques containing >= 1 free vertex (using free_verts[i] as lowest free vertex in clique)
int lns_find_cliques(int c, const int *free_verts, int nfree, int *out_buf, int max_cliques) {
    int k = (c == 0) ? S0 : S1;
    FindCtx ctx = { out_buf, k, max_cliques, 0 };
    bs fixed_mask;
    bs_clear(&fixed_mask);
    for (int v = 0; v < N; v++) if (!is_free[v]) bs_set(&fixed_mask, v);

    // Phase 1: 1-free-vertex cliques (strictly shortest clauses!)
    int cap1 = max_cliques / 2;
    if (cap1 < 8) cap1 = max_cliques;
    int per_v = cap1 / (nfree > 0 ? nfree : 1);
    if (per_v < 4) per_v = 4;

    for (int i = 0; i < nfree && ctx.found < cap1; i++) {
        int fv = free_verts[i];
        bs P;
        bs_and(&P, &G[c][fv], &fixed_mask);
        if (bs_pop(&P) < k - 1) continue;
        stk[0] = fv;
        int prev_lim = ctx.max_cliques;
        int target = ctx.found + per_v;
        if (target > cap1) target = cap1;
        ctx.max_cliques = target;
        find_k_bbmc(c, &P, k - 1, 1, &ctx);
        ctx.max_cliques = prev_lim;
    }

    // Phase 2: if still room (or none found in Phase 1), search ALL cliques touching free_verts
    // (avoiding duplicates by restricting allowed free vertices to free_verts[i+1..nfree-1])
    if (ctx.found < max_cliques) {
        bs allowed = fixed_mask;
        for (int i = nfree - 1; i >= 0 && ctx.found < max_cliques; i--) {
            int fv = free_verts[i];
            bs P;
            bs_and(&P, &G[c][fv], &allowed);
            if (bs_pop(&P) >= k - 1) {
                stk[0] = fv;
                // Only add if it actually wasn't already covered (or allow duplicates, SAT ignores dupes!)
                int prev_lim = ctx.max_cliques;
                int target = ctx.found + (max_cliques - ctx.found);
                if (i > 0 && target > ctx.found + 16) target = ctx.found + 16;
                ctx.max_cliques = target;
                find_k_bbmc(c, &P, k - 1, 1, &ctx);
                ctx.max_cliques = prev_lim;
            }
            bs_set(&allowed, fv);
        }
    }
    return ctx.found;
}

// Full-graph check (returns 0 if 0 cliques of color c, else >=1)
int lns_check_full(int c, int *out_buf, int max_cliques) {
    int k = (c == 0) ? S0 : S1;
    FindCtx ctx = { out_buf, k, max_cliques, 0 };
    bs all;
    bs_clear(&all);
    for (int v = 0; v < N; v++) bs_set(&all, v);
    find_k_bbmc(c, &all, k, 0, &ctx);
    return ctx.found;
}
