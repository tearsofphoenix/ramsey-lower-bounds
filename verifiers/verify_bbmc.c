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

static int g_base_p = 0;
static int g_base_t = 0;
static int g_target_t = 0;
static bs_t g_base_mask;
static uint64_t g_subsets_checked = 0;
static uint64_t g_subsets_pruned_by_base = 0;

/* Enumerate all independent sets I of {g_base_p..N-1} in G (i.e. cliques in ADJ[1]).
 * For each I, common_b = common blue neighbors of I inside [0..g_base_p-1].
 * Any blue K_t in G has I = K cap U and J = K cap Base with |I| + |J| = t, J subset common_b.
 */
static int enum_added_indep(int k, uint64_t allowed_u, const bs_t *common_b) {
    if (k > 0) {
        int need = g_target_t - k;
        if (need <= 0) return 1;
        if (need < g_base_t) {
            g_subsets_checked++;
            if (bbmc_exists(ADJ[1], common_b, need)) return 1;
        } else {
            g_subsets_pruned_by_base++;
        }
    }
    while (allowed_u) {
        int bit = __builtin_ctzll(allowed_u);
        allowed_u &= allowed_u - 1;
        int u = g_base_p + bit;
        bs_t next_cb;
        bs_and(&next_cb, common_b, &ADJ[1][u]);
        uint64_t next_allowed = 0;
        uint64_t rem = allowed_u;
        while (rem) {
            int b2 = __builtin_ctzll(rem);
            rem &= rem - 1;
            int v = g_base_p + b2;
            if (bs_get(&ADJ[1][u], v)) next_allowed |= (1ULL << b2);
        }
        if (enum_added_indep(k + 1, next_allowed, &next_cb)) return 1;
    }
    return 0;
}

static int is_base_circulant(int p) {
    for (int i = 0; i < p; i++) {
        int ni = (i + 1) % p;
        for (int j = i + 1; j < p; j++) {
            int nj = (j + 1) % p;
            if (bs_get(&ADJ[0][i], j) != bs_get(&ADJ[0][ni], nj)) return 0;
        }
    }
    return 1;
}

static int gcd_int(int a, int b) {
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

static int verify_base_blue_clique(int p, int bt) {
    if (!is_base_circulant(p)) {
        return bbmc_exists(ADJ[1], &g_base_mask, bt);
    }
    /* Base[0..p-1] is verified circulant: v -> (v+1) % p is an automorphism.
       Therefore any blue K_bt in base can be shifted to contain vertex 0,
       so base has a blue K_bt iff N_blue(0) & base has a blue K_{bt-1}.
       Further, find all multiplicative automorphisms v -> (a*v) % p fixing 0. */
    int mults[64];
    int n_mults = 0;
    for (int a = 1; a < p && n_mults < 64; a++) {
        if (gcd_int(a, p) != 1) continue;
        int ok = 1;
        for (int j = 1; j < p; j++) {
            int aj = (int)(((long long)a * j) % p);
            if (bs_get(&ADJ[0][0], j) != bs_get(&ADJ[0][0], aj)) {
                ok = 0;
                break;
            }
        }
        if (ok) mults[n_mults++] = a;
    }
    bs_t nb0;
    bs_and(&nb0, &ADJ[1][0], &g_base_mask);
    if (bt <= 2) return (bt == 1) ? 1 : !bs_empty(&nb0);

    /* Iterate over orbits of the verified stabilizer H_0 on P = nb0.
       Invariant: P is closed under H_0. After verifying no blue K_{bt-2} exists
       in P & N_blue(u), no blue K_{bt-1} in P can contain u or any a*u mod p. */
    bs_t P = nb0;
    while (!bs_empty(&P)) {
        int u = -1;
        for (int w = 0; w < NW; w++) {
            if (P.w[w]) { u = (w << 6) + __builtin_ctzll(P.w[w]); break; }
        }
        bs_t sub;
        bs_and(&sub, &P, &ADJ[1][u]);
        if (bbmc_exists(ADJ[1], &sub, bt - 2)) return 1;
        for (int mi = 0; mi < n_mults; mi++) {
            int au = (int)(((long long)mults[mi] * u) % p);
            P.w[au >> 6] &= ~(1ULL << (au & 63));
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 7) {
        fprintf(stderr, "Usage: %s <s> <t> <graph.g6> [--base-prefix <p> <base_t>]\n", argv[0]);
        return 2;
    }
    int s = atoi(argv[1]);
    int t = atoi(argv[2]);
    if (read_g6(argv[3]) != 0) return 2;

    int use_base = 0;
    if (argc == 7) {
        if (strcmp(argv[4], "--base-prefix") != 0) {
            fprintf(stderr, "Unknown option: %s\n", argv[4]);
            return 2;
        }
        use_base = 1;
        g_base_p = atoi(argv[5]);
        g_base_t = atoi(argv[6]);
        g_target_t = t;
        if (g_base_p <= 0 || g_base_p >= N || N - g_base_p > 64) {
            fprintf(stderr, "Invalid base prefix p=%d for N=%d (added count must be 1..64)\n", g_base_p, N);
            return 2;
        }
    }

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
    int has_b = 0;
    if (!use_base) {
        has_b = bbmc_exists(ADJ[1], &all, t);
    } else {
        bs_zero(&g_base_mask);
        for (int i = 0; i < g_base_p; i++) bs_set(&g_base_mask, i);
        int base_has_bt = verify_base_blue_clique(g_base_p, g_base_t);
        if (base_has_bt) {
            fprintf(stderr, "Base prefix [0..%d) has a blue K_%d!\n", g_base_p, g_base_t);
            has_b = 1;
        } else {
            int added = N - g_base_p;
            uint64_t full_u = (added == 64) ? ~0ULL : ((1ULL << added) - 1ULL);
            g_subsets_checked = 0;
            g_subsets_pruned_by_base = 0;
            has_b = enum_added_indep(0, full_u, &g_base_mask);
        }
    }
    uint64_t b_nodes = G_NODES;
    double b_sec = (double)(clock() - c1) / CLOCKS_PER_SEC;

    if (!use_base) {
        printf("n=%d has_red_K%d=%d (nodes=%llu, %.3fs) has_blue_K%d=%d (nodes=%llu, %.3fs) => %s\n",
               N, s, has_r, (unsigned long long)r_nodes, r_sec,
               t, has_b, (unsigned long long)b_nodes, b_sec,
               (!has_r && !has_b) ? "VALID_RAMSEY_WITNESS" : "INVALID");
    } else {
        printf("n=%d (base=%d, base_t=%d) has_red_K%d=%d (nodes=%llu, %.3fs) has_blue_K%d=%d (subsets_checked=%llu, base_pruned=%llu, nodes=%llu, %.3fs) => %s\n",
               N, g_base_p, g_base_t, s, has_r, (unsigned long long)r_nodes, r_sec,
               t, has_b, (unsigned long long)g_subsets_checked,
               (unsigned long long)g_subsets_pruned_by_base,
               (unsigned long long)b_nodes, b_sec,
               (!has_r && !has_b) ? "VALID_RAMSEY_WITNESS" : "INVALID");
    }
    return (!has_r && !has_b) ? 0 : 1;
}
