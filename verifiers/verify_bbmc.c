/*
 * verify_bbmc.c — Independent zero-symmetry exact Ramsey verifier using
 * BBMC / Tomita greedy sequential-coloring branch-and-bound.
 *
 * Usage: ./verify_bbmc <s> <t> <graph.g6>
 * Exits 0 iff G contains no K_s and complement(G) contains no K_t.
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
static inline int  bs_get(const bs_t *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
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
static uint64_t G_NODES = 0;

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
        fprintf(stderr, "Unsupported graph6 header\n");
        return -1;
    }
    if (N <= 0 || N > MAXN) {
        fprintf(stderr, "Invalid N=%d (max %d)\n", N, MAXN);
        return -1;
    }
    for (int i = 0; i < N; i++) {
        bs_zero(&ADJ[0][i]);
        bs_zero(&ADJ[1][i]);
    }
    int bit = 0, val = 0;
    for (int j = 1; j < N; j++) {
        for (int i = 0; i < j; i++) {
            if (bit == 0) {
                val = s[pos++] - 63;
                bit = 6;
            }
            bit--;
            if ((val >> bit) & 1) {
                bs_set(&ADJ[0][i], j);
                bs_set(&ADJ[0][j], i);
            } else {
                bs_set(&ADJ[1][i], j);
                bs_set(&ADJ[1][j], i);
            }
        }
    }
    return 0;
}

static int bbmc_exists(const bs_t *adj, const bs_t *cand, int need) {
    G_NODES++;
    if (need <= 0) return 1;
    if (bs_pop(cand) < need) return 0;
    if (need == 1) return !bs_empty(cand);
    if (need == 2) {
        for (int w = 0; w < NW; w++) {
            uint64_t m = cand->w[w];
            while (m) {
                int v = (w << 6) + __builtin_ctzll(m);
                m &= m - 1;
                bs_t tmp;
                bs_and(&tmp, cand, &adj[v]);
                if (!bs_empty(&tmp)) return 1;
            }
        }
        return 0;
    }

    int order[MAXN], color[MAXN], m = 0;
    bs_t rem = *cand;
    int col = 0;
    while (!bs_empty(&rem)) {
        col++;
        bs_t cur = rem;
        while (!bs_empty(&cur)) {
            int w = 0;
            while (w < NW && !cur.w[w]) w++;
            int v = (w << 6) + __builtin_ctzll(cur.w[w]);
            order[m] = v;
            color[m] = col;
            m++;
            uint64_t mask = 1ULL << (v & 63);
            rem.w[v >> 6] &= ~mask;
            cur.w[v >> 6] &= ~mask;
            for (int k = 0; k < NW; k++) cur.w[k] &= ~adj[v].w[k];
        }
    }
    if (col < need) return 0;

    bs_t p = *cand;
    for (int idx = m - 1; idx >= 0; idx--) {
        if (color[idx] < need) break;
        int v = order[idx];
        p.w[v >> 6] &= ~(1ULL << (v & 63));
        bs_t next;
        bs_and(&next, &p, &adj[v]);
        if (bbmc_exists(adj, &next, need - 1)) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "Usage: %s <s> <t> <graph.g6>\n", argv[0]);
        return 2;
    }
    int s = atoi(argv[1]);
    int t = atoi(argv[2]);
    if (read_g6(argv[3]) != 0) return 2;

    bs_t all;
    bs_zero(&all);
    for (int i = 0; i < N; i++) bs_set(&all, i);

    clock_t c0 = clock();
    G_NODES = 0;
    int has_r = bbmc_exists(ADJ[0], &all, s);
    uint64_t r_nodes = G_NODES;
    double r_sec = (double)(clock() - c0) / CLOCKS_PER_SEC;

    clock_t c1 = clock();
    G_NODES = 0;
    int has_b = bbmc_exists(ADJ[1], &all, t);
    uint64_t b_nodes = G_NODES;
    double b_sec = (double)(clock() - c1) / CLOCKS_PER_SEC;

    printf("n=%d has_red_K%d=%d (nodes=%llu, %.3fs) has_blue_K%d=%d (nodes=%llu, %.3fs) => %s\n",
           N, s, has_r, (unsigned long long)r_nodes, r_sec,
           t, has_b, (unsigned long long)b_nodes, b_sec,
           (!has_r && !has_b) ? "VALID_RAMSEY_WITNESS" : "INVALID");
    return (!has_r && !has_b) ? 0 : 1;
}
