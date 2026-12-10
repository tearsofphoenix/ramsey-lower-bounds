/*
 * verify_ostergard.c — Independent zero-symmetry exact Ramsey verifier using
 * Östergård's bottom-up dynamic programming maximum-clique algorithm (2002).
 * Uses NO graph coloring; prunes solely via DP upper bounds c[v] = omega(G[v..n-1]).
 *
 * Usage: ./verify_ostergard <s> <t> <graph.g6>
 * Exits 0 iff omega(G) < s and omega(complement(G)) < t.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 512
#define NW   8

typedef struct { uint64_t w[NW]; } bs_t;

static inline void bs_zero(bs_t *a) { memset(a, 0, sizeof(*a)); }
static inline void bs_set(bs_t *a, int i) { a->w[i >> 6] |= 1ULL << (i & 63); }
static inline int  bs_empty(const bs_t *a) {
    uint64_t x = 0;
    for (int i = 0; i < NW; i++) x |= a->w[i];
    return x == 0;
}
static inline void bs_and(bs_t *r, const bs_t *a, const bs_t *b) {
    for (int i = 0; i < NW; i++) r->w[i] = a->w[i] & b->w[i];
}
static inline int bs_pop(const bs_t *a) {
    int c = 0;
    for (int i = 0; i < NW; i++) c += __builtin_popcountll(a->w[i]);
    return c;
}

static int N;
static bs_t ADJ[2][MAXN];
static int DP_C[MAXN];
static int BEST_MAX;
static int FOUND_BIGGER;
static uint64_t G_NODES;

static int read_g6(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen"); return -1; }
    static char buf[262144];
    if (!fgets(buf, sizeof(buf), f)) { fclose(f); return -1; }
    fclose(f);
    char *s = buf;
    if (strncmp(s, ">>graph6<<", 10) == 0) s += 10;
    size_t len = strlen(s);
    while (len > 0 && (s[len - 1] == '\n' || s[len - 1] == '\r' || s[len - 1] == ' ')) s[--len] = '\0';
    int pos = 0;
    if (s[0] - 63 < 63) {
        N = s[0] - 63; pos = 1;
    } else if (s[1] - 63 < 63) {
        N = ((s[1] - 63) << 12) | ((s[2] - 63) << 6) | (s[3] - 63);
        pos = 4;
    } else {
        return -1;
    }
    if (N <= 0 || N > MAXN) return -1;
    for (int i = 0; i < N; i++) {
        bs_zero(&ADJ[0][i]);
        bs_zero(&ADJ[1][i]);
    }
    int bit = 0, val = 0;
    for (int j = 1; j < N; j++) {
        for (int i = 0; i < j; i++) {
            if (bit == 0) { val = s[pos++] - 63; bit = 6; }
            bit--;
            if ((val >> bit) & 1) {
                bs_set(&ADJ[0][i], j); bs_set(&ADJ[0][j], i);
            } else {
                bs_set(&ADJ[1][i], j); bs_set(&ADJ[1][j], i);
            }
        }
    }
    return 0;
}

static void ostergard_dfs(const bs_t *adj, bs_t u, int size) {
    G_NODES++;
    if (bs_empty(&u)) {
        if (size > BEST_MAX) {
            BEST_MAX = size;
            FOUND_BIGGER = 1;
        }
        return;
    }
    while (!bs_empty(&u)) {
        if (size + bs_pop(&u) <= BEST_MAX) return;
        int w = 0;
        while (w < NW && !u.w[w]) w++;
        int i = (w << 6) + __builtin_ctzll(u.w[w]);
        if (size + DP_C[i] <= BEST_MAX) return;
        u.w[w] &= u.w[w] - 1;
        bs_t next;
        bs_and(&next, &u, &adj[i]);
        ostergard_dfs(adj, next, size + 1);
        if (FOUND_BIGGER) return;
    }
}

static int exact_omega_ostergard(const bs_t *adj) {
    /* Reorder vertices by non-increasing degree (standard Östergård heuristic) */
    int deg[MAXN], perm[MAXN];
    for (int i = 0; i < N; i++) { deg[i] = bs_pop(&adj[i]); perm[i] = i; }
    for (int i = 0; i < N; i++) {
        int best = i;
        for (int j = i + 1; j < N; j++)
            if (deg[perm[j]] < deg[perm[best]]) best = j; /* min-degree first -> max-degree at end */
        int t = perm[i]; perm[i] = perm[best]; perm[best] = t;
    }
    static bs_t radj[MAXN];
    for (int i = 0; i < N; i++) {
        bs_zero(&radj[i]);
        int u = perm[i];
        for (int j = 0; j < N; j++) {
            int v = perm[j];
            if ((adj[u].w[v >> 6] >> (v & 63)) & 1ULL) bs_set(&radj[i], j);
        }
    }

    BEST_MAX = 0;
    G_NODES = 0;
    for (int i = N - 1; i >= 0; i--) {
        FOUND_BIGGER = 0;
        bs_t s_i;
        bs_zero(&s_i);
        for (int j = i + 1; j < N; j++) {
            if ((radj[i].w[j >> 6] >> (j & 63)) & 1ULL) bs_set(&s_i, j);
        }
        ostergard_dfs(radj, s_i, 1);
        DP_C[i] = BEST_MAX;
    }
    return BEST_MAX;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "Usage: %s <s> <t> <graph.g6>\n", argv[0]);
        return 2;
    }
    int s = atoi(argv[1]);
    int t = atoi(argv[2]);
    if (read_g6(argv[3]) != 0) return 2;

    clock_t c0 = clock();
    int omega_r = exact_omega_ostergard(ADJ[0]);
    uint64_t r_nodes = G_NODES;
    double r_sec = (double)(clock() - c0) / CLOCKS_PER_SEC;

    clock_t c1 = clock();
    int omega_b = exact_omega_ostergard(ADJ[1]);
    uint64_t b_nodes = G_NODES;
    double b_sec = (double)(clock() - c1) / CLOCKS_PER_SEC;

    int ok = (omega_r < s && omega_b < t);
    printf("n=%d exact_omega=%d (nodes=%llu, %.3fs) exact_alpha=%d (nodes=%llu, %.3fs) => %s\n",
           N, omega_r, (unsigned long long)r_nodes, r_sec,
           omega_b, (unsigned long long)b_nodes, b_sec,
           ok ? "VALID_RAMSEY_WITNESS" : "INVALID");
    return ok ? 0 : 1;
}
