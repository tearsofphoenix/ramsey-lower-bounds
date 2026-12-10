// c_oracle.c — Fast BBMC clique finder shared library for CEGAR SAT on Cayley / symmetric graphs
// Compile: cc -O3 -shared -fPIC -o libc_oracle.dylib c_oracle.c

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 512
#define NW   8   // 8 * 64 = 512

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
    int *out;          // flat array of cliques, stride = target_k
    int stk[32];
} SearchCtx;

// Exact BBMC color-ordered search for k-cliques in P (vertices already fixed in stk[0..depth-1]).
// Stops early ONLY when n_found >= max_cliques or branch_found >= branch_cap.
// Therefore: n_found == 0 at end <=> ZERO cliques exist in the searched subgraph!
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
                int v = (i << 6) + b;
                ctx->stk[depth] = v;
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

    // Greedy-coloring order (exact BBMC): every need-clique has a unique max-index vertex
    // whose color >= need!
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

// Find up to max_cliques diverse k-cliques containing root `root` in graph G (adjacency bitsets, stride nw uint64s per vertex).
// At top level inside N(root), we color-order N(root) and branch on vertices with col >= k-1,
// collecting at most `per_branch` cliques per top-level vertex so blocking clauses are diverse.
// Returns total cliques written to `out` (each of length k, with out[i*k + 0] == root).
// GUARANTEED: returns 0 iff ZERO k-cliques containing `root` exist!
int find_cliques_root(int n, int nw, const uint64_t *adj_flat, int root, int k,
                      int max_cliques, int per_branch, uint64_t seed, int *out) {
    if (n > MAXN || nw > NW || k < 2 || k > 32) return -1;
    bs G[MAXN];
    for (int v = 0; v < n; v++) {
        memset(&G[v], 0, sizeof(bs));
        for (int j = 0; j < nw; j++) G[v].w[j] = adj_flat[(size_t)v * nw + j];
    }

    bs P = G[root];
    int p = bs_pop(&P, nw);
    if (p < k - 1) return 0;

    SearchCtx ctx;
    ctx.G = G;
    ctx.nw = nw;
    ctx.target_k = k;
    ctx.max_cliques = max_cliques;
    ctx.branch_cap = per_branch;
    ctx.n_found = 0;
    ctx.branch_found = 0;
    ctx.out = out;
    ctx.stk[0] = root;

    int need = k - 1;
    if (need <= 2) {
        ctx.branch_cap = max_cliques;
        bbmc_find(&ctx, &P, need, 1);
        return ctx.n_found;
    }

    // Color-order P with randomized starting word/vertex rotation? Keep exact coloring, then
    // iterate top-level candidates with col >= need (exact!), resetting branch_found per vertex!
    int verts[MAXN], col[MAXN], nv = 0;
    bs rem = P;
    int color = 0;
    // Slightly vary vertex order inside greedy coloring using seed for clause diversity across calls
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
    // Greedy coloring in randomized order `perm` (still 100% valid proper coloring!)
    uint8_t used[MAXN];
    memset(used, 0, (size_t)np);
    int left = np;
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
            ctx.stk[1] = v;
            ctx.branch_found = 0;
            bbmc_find(&ctx, &Q, need - 1, 2);
        }
    }
    return ctx.n_found;
}

// Fast check: given a Cayley connection set mask (red[0..n-1], where red[0]=0),
// build adjacency bitsets for red (c=0) and blue (c=1) using precomputed diff table diff[u*n + v] = u^-1 * v,
// and find cliques through root 0!
int cayley_oracle(int n, int nw, const int *diff_mat, const uint8_t *red_set,
                  int s, int t, int max_r, int max_b, int per_branch, uint64_t seed,
                  int *out_r, int *out_b, int *nr_out, int *nb_out) {
    if (n > MAXN || nw > NW) return -1;
    uint64_t adj_r[MAXN * NW];
    uint64_t adj_b[MAXN * NW];
    memset(adj_r, 0, (size_t)n * nw * sizeof(uint64_t));
    memset(adj_b, 0, (size_t)n * nw * sizeof(uint64_t));
    for (int u = 0; u < n; u++) {
        const int *row = diff_mat + (size_t)u * n;
        uint64_t *ar = adj_r + (size_t)u * nw;
        uint64_t *ab = adj_b + (size_t)u * nw;
        for (int v = 0; v < n; v++) {
            if (u == v) continue;
            if (red_set[row[v]]) ar[v >> 6] |= 1ULL << (v & 63);
            else                 ab[v >> 6] |= 1ULL << (v & 63);
        }
    }
    *nr_out = find_cliques_root(n, nw, adj_r, 0, s, max_r, per_branch, seed, out_r);
    *nb_out = find_cliques_root(n, nw, adj_b, 0, t, max_b, per_branch, seed ^ 0xA5A5A5A5A5A5A5A5ULL, out_b);
    return 0;
}
