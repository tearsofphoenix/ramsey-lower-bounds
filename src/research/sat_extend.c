#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 512
#define NW 8

typedef struct { uint64_t w[NW]; } bs_t;

static inline void bs_zero(bs_t *a) { memset(a, 0, sizeof(bs_t)); }
static inline void bs_set(bs_t *a, int i) { a->w[i >> 6] |= (1ULL << (i & 63)); }
static inline void bs_clr(bs_t *a, int i) { a->w[i >> 6] &= ~(1ULL << (i & 63)); }
static inline int  bs_get(const bs_t *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline int  bs_empty(const bs_t *a) {
    uint64_t x = 0;
    for (int i = 0; i < NW; i++) x |= a->w[i];
    return x == 0;
}
static inline int bs_pop(const bs_t *a) {
    int c = 0;
    for (int i = 0; i < NW; i++) c += __builtin_popcountll(a->w[i]);
    return c;
}
static inline int bs_first(const bs_t *a) {
    for (int i = 0; i < NW; i++) if (a->w[i]) return (i << 6) + __builtin_ctzll(a->w[i]);
    return -1;
}
static inline void bs_and(bs_t *r, const bs_t *a, const bs_t *b) {
    for (int i = 0; i < NW; i++) r->w[i] = a->w[i] & b->w[i];
}
static inline void bs_andnot(bs_t *r, const bs_t *a, const bs_t *b) {
    for (int i = 0; i < NW; i++) r->w[i] = a->w[i] & ~b->w[i];
}
static inline int bs_disjoint(const bs_t *a, const bs_t *b) {
    for (int i = 0; i < NW; i++) if (a->w[i] & b->w[i]) return 0;
    return 1;
}

static uint64_t rng_s[2] = { 0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL };
static inline uint64_t xorshift(void) {
    uint64_t x = rng_s[0], y = rng_s[1];
    rng_s[0] = y;
    x ^= x << 23;
    rng_s[1] = x ^ y ^ (x >> 17) ^ (y >> 26);
    return rng_s[1] + y;
}
static inline int rnd_int(int n) { return (int)(xorshift() % (uint64_t)n); }

static int N;
static bs_t adj[MAXN];

static int read_g6(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); return -1; }
    static char buf[262144];
    if (!fgets(buf, sizeof(buf), f)) { fclose(f); return -1; }
    fclose(f);
    char *p = buf;
    if (strncmp(p, ">>graph6<<", 10) == 0) p += 10;
    int n;
    if (*p != 126) { n = *p++ - 63; }
    else {
        p++;
        n = ((p[0] - 63) << 12) | ((p[1] - 63) << 6) | (p[2] - 63);
        p += 3;
    }
    if (n > MAXN) { fprintf(stderr, "n=%d > MAXN\n", n); return -1; }
    N = n;
    for (int i = 0; i < n; i++) bs_zero(&adj[i]);
    int bit = 0, val = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (bit == 0) { val = *p++ - 63; bit = 6; }
            bit--;
            if ((val >> bit) & 1) {
                bs_set(&adj[i], j);
                bs_set(&adj[j], i);
            }
        }
    }
    return n;
}

static void write_g6(const char *path, int n) {
    FILE *f = fopen(path, "w");
    if (!f) { perror(path); return; }
    if (n <= 62) {
        fputc(n + 63, f);
    } else {
        fputc(126, f);
        fputc(((n >> 12) & 63) + 63, f);
        fputc(((n >> 6) & 63) + 63, f);
        fputc((n & 63) + 63, f);
    }
    int bit = 5, cur = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (bs_get(&adj[i], j)) cur |= (1 << bit);
            if (bit == 0) { fputc(cur + 63, f); bit = 5; cur = 0; }
            else bit--;
        }
    }
    if (bit != 5) fputc(cur + 63, f);
    fputc('\n', f);
    fclose(f);
}

// Check if adding red edge (u, v) creates a red K4:
// True iff N(u) & N(v) contains an edge!
static int edge_is_k4_safe(int u, int v) {
    if (u == v || bs_get(&adj[u], v)) return 0;
    bs_t cn;
    bs_and(&cn, &adj[u], &adj[v]);
    bs_t tmp = cn;
    while (!bs_empty(&tmp)) {
        int x = bs_first(&tmp);
        bs_clr(&tmp, x);
        if (!bs_disjoint(&adj[x], &cn)) return 0;
    }
    return 1;
}

// Check if whole graph is K4-free
static int graph_is_k4_free(int n) {
    for (int u = 0; u < n; u++) {
        bs_t nu = adj[u];
        while (!bs_empty(&nu)) {
            int v = bs_first(&nu);
            bs_clr(&nu, v);
            if (v <= u) continue;
            bs_t cn;
            bs_and(&cn, &adj[u], &adj[v]);
            bs_t tmp = cn;
            while (!bs_empty(&tmp)) {
                int x = bs_first(&tmp);
                bs_clr(&tmp, x);
                if (!bs_disjoint(&adj[x], &cn)) return 0;
            }
        }
    }
    return 1;
}

// Check if adding vertex v to set S preserves triangle-freeness of S
static int can_add_to_tri_free(const bs_t *S, int v) {
    if (bs_get(S, v)) return 0;
    bs_t ns;
    bs_and(&ns, &adj[v], S);
    bs_t tmp = ns;
    while (!bs_empty(&tmp)) {
        int x = bs_first(&tmp);
        bs_clr(&tmp, x);
        if (!bs_disjoint(&adj[x], &ns)) return 0;
    }
    return 1;
}

// Compact BBMC for checking whether complement of induced subgraph on Vsub has a clique of size >= target
// Max subgraph size <= 384 (6 words)
#define SW 6
typedef struct { uint64_t w[SW]; } sbs_t;
static sbs_t csub[384]; // complement adjacency on induced subgraph (degree-sorted!)
static int sub_n;
static int bbmc_found;
static int bbmc_target;
static uint64_t bbmc_nodes;
static uint64_t bbmc_node_limit;

static void bbmc_dfs(const sbs_t *P, int depth) {
    if (bbmc_found) return;
    if (bbmc_node_limit && ++bbmc_nodes > bbmc_node_limit) { bbmc_found = -1; return; }
    int need = bbmc_target - depth;
    if (need <= 0) { bbmc_found = 1; return; }

    int order[384], color[384], cnt = 0;
    sbs_t U = *P;
    int col = 0;
    while (1) {
        uint64_t any = 0;
        for (int i = 0; i < SW; i++) any |= U.w[i];
        if (!any) break;
        col++;
        sbs_t Q = U;
        while (1) {
            int v = -1;
            for (int i = 0; i < SW; i++) if (Q.w[i]) { v = (i << 6) + __builtin_ctzll(Q.w[i]); break; }
            if (v < 0) break;
            U.w[v >> 6] &= ~(1ULL << (v & 63));
            Q.w[v >> 6] &= ~(1ULL << (v & 63));
            for (int i = 0; i < SW; i++) Q.w[i] &= ~csub[v].w[i];
            order[cnt] = v;
            color[cnt] = col;
            cnt++;
        }
    }

    sbs_t curP = *P;
    for (int idx = cnt - 1; idx >= 0; idx--) {
        if (color[idx] < need) return;
        int v = order[idx];
        curP.w[v >> 6] &= ~(1ULL << (v & 63));
        sbs_t nextP;
        int pop = 0;
        for (int i = 0; i < SW; i++) {
            nextP.w[i] = curP.w[i] & csub[v].w[i];
            pop += __builtin_popcountll(nextP.w[i]);
        }
        if (pop >= need - 1) {
            bbmc_dfs(&nextP, depth + 1);
            if (bbmc_found) return;
        }
    }
}

// Returns 1 if induced subgraph on Vmask has an independent set of size >= target,
// 0 if guaranteed NO independent set of size >= target, -1 if hit node limit.
static int has_indep_set(const bs_t *Vmask, int target, uint64_t node_limit) {
    int verts[384], vn = 0;
    bs_t tmp = *Vmask;
    while (!bs_empty(&tmp)) {
        int v = bs_first(&tmp);
        bs_clr(&tmp, v);
        verts[vn++] = v;
    }
    if (vn < target) return 0;
    if (target <= 0) return 1;
    if (target == 1) return vn >= 1;

    // Sort by complement degree descending (i.e. red degree ascending) for best BBMC pruning
    int rdeg[384], perm[384];
    for (int i = 0; i < vn; i++) {
        bs_t inter;
        bs_and(&inter, &adj[verts[i]], Vmask);
        rdeg[i] = bs_pop(&inter);
        perm[i] = i;
    }
    // Simple insertion sort by rdeg ascending (complement deg descending)
    for (int i = 1; i < vn; i++) {
        int key = perm[i], kd = rdeg[key], j = i - 1;
        while (j >= 0 && rdeg[perm[j]] > kd) { perm[j + 1] = perm[j]; j--; }
        perm[j + 1] = key;
    }
    int map[384];
    for (int i = 0; i < vn; i++) map[i] = verts[perm[i]];

    sub_n = vn;
    for (int i = 0; i < vn; i++) memset(&csub[i], 0, sizeof(sbs_t));
    for (int i = 0; i < vn; i++) {
        int u = map[i];
        for (int j = i + 1; j < vn; j++) {
            int v = map[j];
            if (!bs_get(&adj[u], v)) {
                csub[i].w[j >> 6] |= (1ULL << (j & 63));
                csub[j].w[i >> 6] |= (1ULL << (i & 63));
            }
        }
    }
    sbs_t P;
    memset(&P, 0, sizeof(sbs_t));
    for (int i = 0; i < vn; i++) P.w[i >> 6] |= (1ULL << (i & 63));
    bbmc_found = 0;
    bbmc_target = target;
    bbmc_nodes = 0;
    bbmc_node_limit = node_limit;
    bbmc_dfs(&P, 0);
    return bbmc_found;
}

// Check if G \ S has NO independent set of size target, knowing base [0..base_n-1] has alpha <= base_alpha
static int check_no_indep_after_S(const bs_t *S, int base_n, int base_alpha, int target, uint64_t node_limit) {
    bs_t Rbase;
    bs_zero(&Rbase);
    for (int i = 0; i < base_n; i++) if (!bs_get(S, i)) bs_set(&Rbase, i);

    int ru[64], run = 0;
    for (int i = base_n; i < N; i++) if (!bs_get(S, i)) ru[run++] = i;

    // Enumerate all independent subsets of ru via recursion
    // Stack-based small recursion since run <= 20 typically
    int stack_idx[64], stack_sz = 0;
    // Actually recursive helper using simple bitmask if run <= 20
    if (run > 20) {
        // Fallback: full BBMC on R = V \ S
        bs_t R;
        bs_zero(&R);
        for (int i = 0; i < N; i++) if (!bs_get(S, i)) bs_set(&R, i);
        int res = has_indep_set(&R, target, node_limit);
        return (res == 0) ? 1 : 0;
    }

    // Build adjacency bitmask on ru
    uint32_t ru_adj[20];
    for (int i = 0; i < run; i++) {
        ru_adj[i] = 0;
        for (int j = 0; j < run; j++) {
            if (i != j && bs_get(&adj[ru[i]], ru[j])) ru_adj[i] |= (1u << j);
        }
    }

    // Generate all independent sets of ru (order larger first so fast fail!)
    uint32_t isets[8192];
    int n_isets = 0;
    // DFS over ru
    uint32_t stk_mask[25];
    int stk_pos[25], sp = 0;
    stk_mask[0] = 0; stk_pos[0] = 0; sp = 1;
    while (sp > 0) {
        sp--;
        uint32_t m = stk_mask[sp];
        int pos = stk_pos[sp];
        if (pos == run) {
            if (n_isets < 8192) isets[n_isets++] = m;
            continue;
        }
        // Option 1: skip pos
        stk_mask[sp] = m; stk_pos[sp] = pos + 1; sp++;
        // Option 2: include pos if no edges to m
        if ((ru_adj[pos] & m) == 0) {
            stk_mask[sp] = m | (1u << pos); stk_pos[sp] = pos + 1; sp++;
        }
    }

    // Check from largest |I_U| to smallest (largest has smallest target & smallest Rbase, fastest!)
    for (int k = run; k >= 0; k--) {
        int need = target - k;
        if (k == 0 && need > base_alpha) continue; // base guaranteed to have no indep set of size > base_alpha!
        for (int ii = 0; ii < n_isets; ii++) {
            uint32_t m = isets[ii];
            if (__builtin_popcount(m) != k) continue;
            bs_t sub = Rbase;
            for (int j = 0; j < run; j++) {
                if ((m >> j) & 1) bs_andnot(&sub, &sub, &adj[ru[j]]);
            }
            if (bs_pop(&sub) < need) continue;
            int res = has_indep_set(&sub, need, node_limit);
            if (res != 0) return 0; // found indep set or timed out
        }
    }
    return 1; // CERTIFIED NO independent set of size target!
}

// Saturate low-degree vertices U = [base_n .. N-1] with safe red edges into [0..N-1]
static int saturate_U(int base_n, int mode) {
    int added = 0;
    // Collect candidate pairs (u in U, v in V)
    int cand_u[16384], cand_v[16384], nc = 0;
    for (int u = base_n; u < N; u++) {
        for (int v = 0; v < N; v++) {
            if (u == v) continue;
            if (v >= base_n && v < u) continue;
            if (!bs_get(&adj[u], v) && edge_is_k4_safe(u, v)) {
                if (nc < 16384) { cand_u[nc] = u; cand_v[nc] = v; nc++; }
            }
        }
    }
    if (mode == 0) {
        // Shuffle candidates randomly
        for (int i = nc - 1; i > 0; i--) {
            int j = rnd_int(i + 1);
            int tu = cand_u[i]; cand_u[i] = cand_u[j]; cand_u[j] = tu;
            int tv = cand_v[i]; cand_v[i] = cand_v[j]; cand_v[j] = tv;
        }
        for (int i = 0; i < nc; i++) {
            int u = cand_u[i], v = cand_v[i];
            if (edge_is_k4_safe(u, v)) {
                bs_set(&adj[u], v);
                bs_set(&adj[v], u);
                added++;
            }
        }
    } else {
        // Greedy: always pick a safe edge incident to the minimum-degree vertex in U
        // (balanced saturation across all low-degree vertices!)
        while (1) {
            int best_u = -1, best_deg = 1000000;
            int best_vs[MAXN], nbest = 0;
            for (int u = base_n; u < N; u++) {
                int d = bs_pop(&adj[u]);
                if (d > best_deg) continue;
                int vs[MAXN], nv = 0;
                for (int v = 0; v < N; v++) {
                    if (v != u && edge_is_k4_safe(u, v)) vs[nv++] = v;
                }
                if (nv == 0) continue;
                if (d < best_deg) {
                    best_deg = d; best_u = u; nbest = nv;
                    memcpy(best_vs, vs, nv * sizeof(int));
                } else if (d == best_deg && rnd_int(2) == 0) {
                    best_u = u; nbest = nv;
                    memcpy(best_vs, vs, nv * sizeof(int));
                }
            }
            if (best_u < 0) break;
            int v = best_vs[rnd_int(nbest)];
            bs_set(&adj[best_u], v);
            bs_set(&adj[v], best_u);
            added++;
        }
    }
    return added;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <g6> <t> <base_n> <base_alpha> <out_prefix> [trials] [seed]\n", argv[0]);
        return 1;
    }
    const char *g6 = argv[1];
    int t = atoi(argv[2]);
    int base_n = atoi(argv[3]);
    int base_alpha = atoi(argv[4]);
    const char *out_prefix = argv[5];
    int trials = (argc > 6) ? atoi(argv[6]) : 200;
    uint64_t seed = (argc > 7) ? (uint64_t)atoll(argv[7]) : (uint64_t)time(NULL);
    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= (seed + 1) * 0xbf58476d1ce4e5b9ULL;
    for (int i = 0; i < 10; i++) xorshift();

    if (read_g6(g6) < 0) return 1;
    printf("Loaded %s: N=%d, t=%d, base_n=%d (base_alpha=%d), k4_free=%d\n",
           g6, N, t, base_n, base_alpha, graph_is_k4_free(N));

    // Save original graph
    static bs_t orig_adj[MAXN];
    int orig_N = N;
    memcpy(orig_adj, adj, sizeof(orig_adj));

    // Outer loop: try to extend repeatedly (+1, +2, +3, ...)
    int best_N = orig_N;
    for (int round = 0; round < trials; round++) {
        // Restore current best or original
        if (best_N == orig_N) {
            N = orig_N;
            memcpy(adj, orig_adj, sizeof(orig_adj));
            int added = saturate_U(base_n, round % 2);
            if (round == 0) {
                printf("Round 0 saturated U: +%d safe red edges. Degrees in U:", added);
                for (int u = base_n; u < N; u++) printf(" %d:%d", u, bs_pop(&adj[u]));
                printf("\n");
                fflush(stdout);
            }
        }

        // Try multiple candidate neighborhoods S for a new vertex w
        int inner_tries = 25;
        int extended_this_round = 0;
        for (int it = 0; it < inner_tries; it++) {
            bs_t S;
            bs_zero(&S);

            // Step 1: Seed S with a maximal triangle-free subset of U = [base_n .. N-1]
            int uord[64], un = N - base_n;
            for (int i = 0; i < un; i++) uord[i] = base_n + i;
            // Bias: put higher-degree U vertices (like clones!) first half the time, random half the time
            if (it % 2 == 0) {
                // Sort U by degree descending with random tie-break
                for (int i = 0; i < un; i++) {
                    for (int j = i + 1; j < un; j++) {
                        int di = bs_pop(&adj[uord[i]]), dj = bs_pop(&adj[uord[j]]);
                        if (dj > di || (dj == di && rnd_int(2))) {
                            int tmp = uord[i]; uord[i] = uord[j]; uord[j] = tmp;
                        }
                    }
                }
            } else {
                for (int i = un - 1; i > 0; i--) {
                    int j = rnd_int(i + 1);
                    int tmp = uord[i]; uord[i] = uord[j]; uord[j] = tmp;
                }
            }
            for (int i = 0; i < un; i++) {
                if (can_add_to_tri_free(&S, uord[i])) bs_set(&S, uord[i]);
            }

            // Compute union of neighborhoods of remaining U \ S in base
            bs_t covered;
            bs_zero(&covered);
            int rem_u = 0;
            for (int u = base_n; u < N; u++) {
                if (!bs_get(&S, u)) {
                    rem_u++;
                    for (int w = 0; w < NW; w++) covered.w[w] |= adj[u].w[w];
                }
            }

            // Step 2: Extend S into base [0..base_n-1], prioritizing vertices NOT in 'covered' (uncovered base vertices!)
            int bord[MAXN];
            for (int i = 0; i < base_n; i++) bord[i] = i;
            for (int i = base_n - 1; i > 0; i--) {
                int j = rnd_int(i + 1);
                int tmp = bord[i]; bord[i] = bord[j]; bord[j] = tmp;
            }
            // First pass: vertices NOT adjacent to ALL remaining U (actually NOT in covered, or fewest adj to rem_u)
            if (it % 3 != 2) {
                for (int i = 0; i < base_n; i++) {
                    int v = bord[i];
                    if (!bs_get(&covered, v) && can_add_to_tri_free(&S, v)) bs_set(&S, v);
                }
            }
            // Second pass: any remaining base vertex
            for (int i = 0; i < base_n; i++) {
                int v = bord[i];
                if (can_add_to_tri_free(&S, v)) bs_set(&S, v);
            }

            // Check if G \ S has no independent set of size t-1!
            int ok = check_no_indep_after_S(&S, base_n, base_alpha, t - 1, 2000000ULL);
            if (ok) {
                // Attach new vertex w = N with neighborhood S!
                int w = N++;
                bs_zero(&adj[w]);
                for (int i = 0; i < w; i++) {
                    if (bs_get(&S, i)) {
                        bs_set(&adj[w], i);
                        bs_set(&adj[i], w);
                    }
                }
                int k4ok = graph_is_k4_free(N);
                printf("*** BREAKTHROUGH! Extended to N=%d (R(4,%d) >= %d)! |S|=%d, rem_U=%d, k4_free=%d ***\n",
                       N, t, N + 1, bs_pop(&S), rem_u, k4ok);
                fflush(stdout);
                if (!k4ok) { fprintf(stderr, "BUG: K4 created!\n"); exit(2); }

                char fname[512];
                snprintf(fname, sizeof(fname), "%s_n%d.g6", out_prefix, N);
                write_g6(fname, N);
                if (N > best_N) {
                    best_N = N;
                    memcpy(orig_adj, adj, sizeof(adj));
                    orig_N = N;
                }
                // Try saturating again and keep pushing!
                saturate_U(base_n, 1);
                extended_this_round = 1;
                break;
            }
        }
        if (extended_this_round) continue;
        if (round % 20 == 19) {
            printf("[round %d/%d] best_N=%d\n", round + 1, trials, best_N);
            fflush(stdout);
        }
    }
    printf("Done. Best N=%d (R(4,%d) >= %d)\n", best_N, t, best_N + 1);
    return 0;
}
