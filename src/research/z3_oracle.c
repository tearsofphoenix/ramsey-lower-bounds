// z3_oracle.c — Fast BBMC clique oracles for:
//   1) 3-block Z_m-invariant asymmetric graphs (N = 3m)
//   2) Apex + 2-block Z_m-invariant asymmetric graphs (N = 2m + 1)
// Compile: cc -O3 -Wall -shared -fPIC -o libc_z3_oracle.dylib z3_oracle.c

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 512
#define NW   8

typedef struct { uint64_t w[NW]; } bs;

static inline int bs_pop(const bs *a, int nw) {
    int c = 0;
    for (int i = 0; i < nw; i++) c += __builtin_popcountll(a->w[i]);
    return c;
}
static inline int bs_empty(const bs *a, int nw) {
    uint64_t x = 0;
    for (int i = 0; i < nw; i++) x |= a->w[i];
    return x == 0;
}
static inline int bs_first(const bs *a, int nw) {
    for (int i = 0; i < nw; i++)
        if (a->w[i]) return (i << 6) + __builtin_ctzll(a->w[i]);
    return -1;
}
static inline void bs_clr(bs *a, int v) { a->w[v >> 6] &= ~(1ULL << (v & 63)); }

typedef struct {
    const bs *G;
    int nw;
    int target_k;
    int max_cliques;
    int branch_cap;
    int n_found;
    int branch_found;
    int *out;
    int stk[32];
} SearchCtx;

static void bbmc_find(SearchCtx *ctx, const bs *P, int need, int depth) {
    if (ctx->n_found >= ctx->max_cliques || ctx->branch_found >= ctx->branch_cap) return;
    int nw = ctx->nw;
    int p = bs_pop(P, nw);
    if (p < need) return;

    if (need == 1) {
        for (int i = 0; i < nw; i++) {
            uint64_t w = P->w[i];
            while (w) {
                int b = __builtin_ctzll(w);
                w &= w - 1;
                ctx->stk[depth] = (i << 6) + b;
                memcpy(ctx->out + (size_t)ctx->n_found * ctx->target_k, ctx->stk, (size_t)ctx->target_k * sizeof(int));
                ctx->n_found++;
                ctx->branch_found++;
                if (ctx->n_found >= ctx->max_cliques || ctx->branch_found >= ctx->branch_cap) return;
            }
        }
        return;
    }

    if (need == 2) {
        bs R = *P;
        for (int i = 0; i < nw; i++) {
            uint64_t w = R.w[i];
            while (w) {
                int b = __builtin_ctzll(w);
                w &= w - 1;
                R.w[i] &= ~(1ULL << b);
                int v = (i << 6) + b;
                ctx->stk[depth] = v;
                for (int j = i; j < nw; j++) {
                    uint64_t m = R.w[j] & ctx->G[v].w[j];
                    while (m) {
                        int b2 = __builtin_ctzll(m);
                        m &= m - 1;
                        ctx->stk[depth + 1] = (j << 6) + b2;
                        memcpy(ctx->out + (size_t)ctx->n_found * ctx->target_k, ctx->stk, (size_t)ctx->target_k * sizeof(int));
                        ctx->n_found++;
                        ctx->branch_found++;
                        if (ctx->n_found >= ctx->max_cliques || ctx->branch_found >= ctx->branch_cap) return;
                    }
                }
            }
        }
        return;
    }

    int verts[MAXN], col[MAXN], nv = 0;
    bs rem = *P;
    int color = 0;
    while (!bs_empty(&rem, nw)) {
        color++;
        bs avail = rem;
        while (!bs_empty(&avail, nw)) {
            int v = bs_first(&avail, nw);
            verts[nv] = v;
            col[nv] = color;
            nv++;
            bs_clr(&rem, v);
            bs_clr(&avail, v);
            for (int i = 0; i < nw; i++) avail.w[i] &= ~ctx->G[v].w[i];
        }
    }
    if (color < need) return;

    bs cur = *P, Q;
    for (int idx = nv - 1; idx >= 0; idx--) {
        if (col[idx] < need) break;
        int v = verts[idx];
        bs_clr(&cur, v);
        int qpop = 0;
        for (int i = 0; i < nw; i++) {
            Q.w[i] = cur.w[i] & ctx->G[v].w[i];
            qpop += __builtin_popcountll(Q.w[i]);
        }
        if (qpop >= need - 1) {
            ctx->stk[depth] = v;
            bbmc_find(ctx, &Q, need - 1, depth + 1);
            if (ctx->n_found >= ctx->max_cliques || ctx->branch_found >= ctx->branch_cap) return;
        }
    }
}

static uint64_t xorshift(uint64_t *s) {
    uint64_t x = *s;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    *s = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static int find_cliques_prefix(const bs *G, int nw, const int *prefix, int nprefix,
                               const bs *P_in, int target_k,
                               int max_cliques, int per_branch, uint64_t seed, int *out) {
    bs P = *P_in;
    int need = target_k - nprefix;
    int p = bs_pop(&P, nw);
    if (need <= 0 || p < need || max_cliques <= 0) return 0;

    SearchCtx ctx;
    ctx.G = G;
    ctx.nw = nw;
    ctx.target_k = target_k;
    ctx.max_cliques = max_cliques;
    ctx.branch_cap = per_branch;
    ctx.n_found = 0;
    ctx.branch_found = 0;
    ctx.out = out;
    for (int i = 0; i < nprefix; i++) ctx.stk[i] = prefix[i];

    if (need <= 2) {
        ctx.branch_cap = max_cliques;
        bbmc_find(&ctx, &P, need, nprefix);
        return ctx.n_found;
    }

    int perm[MAXN], np = 0;
    for (int i = 0; i < nw; i++) {
        uint64_t w = P.w[i];
        while (w) {
            int b = __builtin_ctzll(w); w &= w - 1;
            perm[np++] = (i << 6) + b;
        }
    }
    uint64_t rng = seed ? seed : 0x9E3779B97F4A7C15ULL;
    for (int i = np - 1; i > 0; i--) {
        int j = (int)(xorshift(&rng) % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }

    int verts[MAXN], col[MAXN], nv = 0;
    bs rem = P;
    uint8_t used[MAXN];
    memset(used, 0, (size_t)np);
    int left = np, color = 0;
    while (left > 0) {
        color++;
        bs avail = rem;
        for (int pi = 0; pi < np; pi++) {
            if (used[pi]) continue;
            int v = perm[pi];
            if ((avail.w[v >> 6] >> (v & 63)) & 1ULL) {
                used[pi] = 1;
                left--;
                verts[nv] = v;
                col[nv] = color;
                nv++;
                bs_clr(&rem, v);
                for (int i = 0; i < nw; i++) avail.w[i] &= ~G[v].w[i];
            }
        }
    }
    if (color < need) return 0;

    bs cur = P, Q;
    for (int idx = nv - 1; idx >= 0; idx--) {
        if (col[idx] < need) break;
        if (ctx.n_found >= max_cliques) break;
        int v = verts[idx];
        bs_clr(&cur, v);
        int qpop = 0;
        for (int i = 0; i < nw; i++) {
            Q.w[i] = cur.w[i] & G[v].w[i];
            qpop += __builtin_popcountll(Q.w[i]);
        }
        if (qpop >= need - 1) {
            ctx.stk[nprefix] = v;
            ctx.branch_found = 0;
            bbmc_find(&ctx, &Q, need - 1, nprefix + 1);
        }
    }
    return ctx.n_found;
}

static inline void add_edge_pair(bs *Gr, bs *Gb, int u, int v, int is_red) {
    if (is_red) {
        Gr[u].w[v >> 6] |= 1ULL << (v & 63);
        Gr[v].w[u >> 6] |= 1ULL << (u & 63);
    } else {
        Gb[u].w[v >> 6] |= 1ULL << (v & 63);
        Gb[v].w[u >> 6] |= 1ULL << (u & 63);
    }
}

// 1) 3-block Z_m asymmetric oracle (N = 3m)
int z3_oracle(int m,
              const uint8_t *A0, const uint8_t *A1, const uint8_t *A2,
              const uint8_t *C01, const uint8_t *C02, const uint8_t *C12,
              int s, int t, int max_r, int max_b, int per_branch, uint64_t seed,
              int *out_r, int *out_b, int *nr_out, int *nb_out) {
    int n = 3 * m;
    int nw = (n + 63) / 64;
    if (n > MAXN || nw > NW) return -1;

    bs Gr[MAXN], Gb[MAXN], mv0, mv1, mv2, mv12;
    memset(Gr, 0, (size_t)n * sizeof(bs));
    memset(Gb, 0, (size_t)n * sizeof(bs));
    memset(&mv0, 0, sizeof(bs));
    memset(&mv1, 0, sizeof(bs));
    memset(&mv2, 0, sizeof(bs));
    memset(&mv12, 0, sizeof(bs));
    for (int v = 0; v < m; v++) mv0.w[v >> 6] |= 1ULL << (v & 63);
    for (int v = m; v < 2 * m; v++) {
        mv1.w[v >> 6] |= 1ULL << (v & 63);
        mv12.w[v >> 6] |= 1ULL << (v & 63);
    }
    for (int v = 2 * m; v < 3 * m; v++) {
        mv2.w[v >> 6] |= 1ULL << (v & 63);
        mv12.w[v >> 6] |= 1ULL << (v & 63);
    }

    for (int x = 0; x < m; x++) {
        for (int y = x + 1; y < m; y++) {
            int d = y - x;
            add_edge_pair(Gr, Gb, x, y, A0[d]);
            add_edge_pair(Gr, Gb, m + x, m + y, A1[d]);
            add_edge_pair(Gr, Gb, 2 * m + x, 2 * m + y, A2[d]);
        }
        for (int y = 0; y < m; y++) {
            int d = y - x;
            if (d < 0) d += m;
            add_edge_pair(Gr, Gb, x, m + y, C01[d]);
            add_edge_pair(Gr, Gb, x, 2 * m + y, C02[d]);
            add_edge_pair(Gr, Gb, m + x, 2 * m + y, C12[d]);
        }
    }

    int r0 = 0, r1 = m, r2 = 2 * m;
    int nr = 0;
    if (max_r > 0) {
        int q = max_r / 4; if (q < 1) q = 1;
        bs p0, p1, p2, p12;
        for (int i = 0; i < nw; i++) {
            p0.w[i] = Gr[0].w[i] & mv0.w[i];
            p1.w[i] = Gr[m].w[i] & mv1.w[i];
            p2.w[i] = Gr[2 * m].w[i] & mv2.w[i];
            p12.w[i] = Gr[m].w[i] & mv12.w[i];
        }
        nr += find_cliques_prefix(Gr, nw, &r0, 1, &p0, s, q, per_branch, seed + 1, out_r);
        if (nr < max_r) nr += find_cliques_prefix(Gr, nw, &r1, 1, &p1, s, q, per_branch, seed + 2, out_r + (size_t)nr * s);
        if (nr < max_r) nr += find_cliques_prefix(Gr, nw, &r2, 1, &p2, s, q, per_branch, seed + 3, out_r + (size_t)nr * s);
        if (nr < max_r) nr += find_cliques_prefix(Gr, nw, &r1, 1, &p12, s, (max_r - nr + 1) / 2, per_branch, seed + 4, out_r + (size_t)nr * s);
        if (nr < max_r) nr += find_cliques_prefix(Gr, nw, &r0, 1, &Gr[0], s, max_r - nr, per_branch, seed + 5, out_r + (size_t)nr * s);
    }

    int nb = 0;
    if (max_b > 0) {
        int q = max_b / 4; if (q < 1) q = 1;
        bs p0, p1, p2, p12;
        for (int i = 0; i < nw; i++) {
            p0.w[i] = Gb[0].w[i] & mv0.w[i];
            p1.w[i] = Gb[m].w[i] & mv1.w[i];
            p2.w[i] = Gb[2 * m].w[i] & mv2.w[i];
            p12.w[i] = Gb[m].w[i] & mv12.w[i];
        }
        nb += find_cliques_prefix(Gb, nw, &r0, 1, &p0, t, q, per_branch, seed ^ 0x11111111ULL, out_b);
        if (nb < max_b) nb += find_cliques_prefix(Gb, nw, &r1, 1, &p1, t, q, per_branch, seed ^ 0x22222222ULL, out_b + (size_t)nb * t);
        if (nb < max_b) nb += find_cliques_prefix(Gb, nw, &r2, 1, &p2, t, q, per_branch, seed ^ 0x33333333ULL, out_b + (size_t)nb * t);
        if (nb < max_b) nb += find_cliques_prefix(Gb, nw, &r1, 1, &p12, t, (max_b - nb + 1) / 2, per_branch, seed ^ 0x44444444ULL, out_b + (size_t)nb * t);
        if (nb < max_b) nb += find_cliques_prefix(Gb, nw, &r0, 1, &Gb[0], t, max_b - nb, per_branch, seed ^ 0x55555555ULL, out_b + (size_t)nb * t);
    }

    *nr_out = nr;
    *nb_out = nb;
    return 0;
}

// 2) Apex + 2-block Z_m asymmetric oracle (N = 2m + 1)
// Vertex 2m is connected RED to all of V0=[0..m-1] and BLUE to all of V1=[m..2m-1].
// Valid iff: V0 has no red K_{s-1}, V1 has no blue K_{t-1}, and V0uV1 has no red K_s or blue K_t.
int z2_apex_oracle(int m,
                   const uint8_t *A, const uint8_t *B, const uint8_t *C,
                   int s, int t, int max_r, int max_b, int per_branch, uint64_t seed,
                   int *out_r, int *out_b, int *nr_out, int *nb_out) {
    int n = 2 * m;
    int nw = (n + 63) / 64;
    if (n > MAXN || nw > NW) return -1;

    bs Gr[MAXN], Gb[MAXN], mv0, mv1;
    memset(Gr, 0, (size_t)n * sizeof(bs));
    memset(Gb, 0, (size_t)n * sizeof(bs));
    memset(&mv0, 0, sizeof(bs));
    memset(&mv1, 0, sizeof(bs));
    for (int v = 0; v < m; v++) mv0.w[v >> 6] |= 1ULL << (v & 63);
    for (int v = m; v < 2 * m; v++) mv1.w[v >> 6] |= 1ULL << (v & 63);

    for (int x = 0; x < m; x++) {
        for (int y = x + 1; y < m; y++) {
            int d = y - x;
            add_edge_pair(Gr, Gb, x, y, A[d]);
            add_edge_pair(Gr, Gb, m + x, m + y, B[d]);
        }
        for (int y = 0; y < m; y++) {
            int d = y - x;
            if (d < 0) d += m;
            add_edge_pair(Gr, Gb, x, m + y, C[d]);
        }
    }

    int nr = 0;
    if (max_r > 0) {
        int third = max_r / 3; if (third < 1) third = 1;
        bs p0, p1;
        for (int i = 0; i < nw; i++) {
            p0.w[i] = Gr[0].w[i] & mv0.w[i];
            p1.w[i] = Gr[m].w[i] & mv1.w[i];
        }
        // Red K_{s-1} in V0 (with apex 2m -> red K_s)
        int pref_a0[2] = {2 * m, 0};
        nr += find_cliques_prefix(Gr, nw, pref_a0, 2, &p0, s, third, per_branch, seed + 1, out_r);
        // Red K_s in V1
        int r1 = m, r0 = 0;
        if (nr < max_r) nr += find_cliques_prefix(Gr, nw, &r1, 1, &p1, s, third, per_branch, seed + 2, out_r + (size_t)nr * s);
        // Red K_s in V0 u V1
        if (nr < max_r) nr += find_cliques_prefix(Gr, nw, &r0, 1, &Gr[0], s, max_r - nr, per_branch, seed + 3, out_r + (size_t)nr * s);
    }

    int nb = 0;
    if (max_b > 0) {
        int third = max_b / 3; if (third < 1) third = 1;
        bs p0, p1;
        for (int i = 0; i < nw; i++) {
            p0.w[i] = Gb[0].w[i] & mv0.w[i];
            p1.w[i] = Gb[m].w[i] & mv1.w[i];
        }
        // Blue K_{t-1} in V1 (with apex 2m -> blue K_t)
        int pref_a1[2] = {2 * m, m};
        nb += find_cliques_prefix(Gb, nw, pref_a1, 2, &p1, t, third, per_branch, seed ^ 0xA5A5A5A5ULL, out_b);
        // Blue K_t in V0
        int r0 = 0;
        if (nb < max_b) nb += find_cliques_prefix(Gb, nw, &r0, 1, &p0, t, third, per_branch, seed ^ 0x3C3C3C3CULL, out_b + (size_t)nb * t);
        // Blue K_t in V0 u V1
        if (nb < max_b) nb += find_cliques_prefix(Gb, nw, &r0, 1, &Gb[0], t, max_b - nb, per_branch, seed ^ 0x5A5A5A5AULL, out_b + (size_t)nb * t);
    }

    *nr_out = nr;
    *nb_out = nb;
    return 0;
}
