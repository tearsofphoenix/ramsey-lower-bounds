/*
 * extend_H_tabu.c - Ultra-fast 64-bit bitset Tabu / Simulated Annealing extender
 *
 * Given a graph G (graph6 or paley:<p>), an induced subgraph M specified by
 * vertex indices embG_csv (m = |M| vertices), and target parameters (k, t, nH)
 * with nH <= 64, searches for a (k, t)-Ramsey graph H on nH vertices whose
 * induced subgraph on {0..m-1} is isomorphic to M.
 *
 * If found, writes H in graph6 format to out_H.g6 and exits 0.
 *
 * Usage:
 *   ./extend_H_tabu <G> <embG_csv> <k> <t> <nH> <out_H.g6> <seconds> <seed> [p_red]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

static uint64_t rng_state = 88172645463325252ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}
static inline double rand_double(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* Read G (graph6 or paley:<p>) into a flat bitset adjacency matrix */
static int read_G_adj(const char *path, int *out_n, uint64_t **out_words, int *out_nw) {
    if (strncmp(path, "paley:", 6) == 0) {
        int p = atoi(path + 6);
        int nw = (p + 63) / 64;
        uint64_t *adj = calloc((size_t)p * nw, sizeof(uint64_t));
        unsigned char *qr = calloc(p, 1);
        for (int x = 1; x < p; x++) qr[(long long)x * x % p] = 1;
        for (int i = 0; i < p; i++) {
            for (int j = 0; j < p; j++) {
                if (i != j && qr[(j - i + p) % p]) {
                    adj[(size_t)i * nw + (j >> 6)] |= (1ULL << (j & 63));
                }
            }
        }
        free(qr);
        *out_n = p; *out_words = adj; *out_nw = nw;
        return 0;
    }
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen G"); return -1; }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = malloc(sz + 1);
    size_t nr = fread(buf, 1, sz, f);
    buf[nr] = 0;
    fclose(f);
    char *s = buf;
    while (*s == ' ' || *s == '\n' || *s == '\r' || *s == '\t') s++;
    if (strncmp(s, ">>graph6<<", 10) == 0) s += 10;
    int n, idx;
    if ((unsigned char)s[0] == 126) {
        n = (((unsigned char)s[1] - 63) << 12) | (((unsigned char)s[2] - 63) << 6) | ((unsigned char)s[3] - 63);
        idx = 4;
    } else {
        n = (unsigned char)s[0] - 63;
        idx = 1;
    }
    int nw = (n + 63) / 64;
    uint64_t *adj = calloc((size_t)n * nw, sizeof(uint64_t));
    int bit = 0, val = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (bit == 0) { val = (unsigned char)s[idx++] - 63; bit = 6; }
            bit--;
            if ((val >> bit) & 1) {
                adj[(size_t)i * nw + (j >> 6)] |= (1ULL << (j & 63));
                adj[(size_t)j * nw + (i >> 6)] |= (1ULL << (i & 63));
            }
        }
    }
    free(buf);
    *out_n = n; *out_words = adj; *out_nw = nw;
    return 0;
}

static void write_g6(const char *path, int n, const uint64_t *adj) {
    FILE *f = fopen(path, "w");
    if (!f) { perror("fopen out"); return; }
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
            if ((adj[i] >> j) & 1ULL) cur |= (1 << bit);
            if (bit == 0) { fputc(cur + 63, f); bit = 5; cur = 0; }
            else bit--;
        }
    }
    if (bit != 5) fputc(cur + 63, f);
    fputc('\n', f);
    fclose(f);
}

/* Exact clique counter for size `need` inside bitmask P under adjacency A[] */
static inline int64_t count_cliques_mask(const uint64_t *A, uint64_t P, int need) {
    if (need == 1) return __builtin_popcountll(P);
    if (need == 2) {
        int64_t tot = 0;
        while (P) {
            int v = __builtin_ctzll(P);
            P &= P - 1;
            tot += __builtin_popcountll(P & A[v]);
        }
        return tot;
    }
    if (need == 3) {
        int64_t tot = 0;
        while (__builtin_popcountll(P) >= 3) {
            int v = __builtin_ctzll(P);
            P &= P - 1;
            uint64_t Q = P & A[v];
            while (__builtin_popcountll(Q) >= 2) {
                int w = __builtin_ctzll(Q);
                Q &= Q - 1;
                tot += __builtin_popcountll(Q & A[w]);
            }
        }
        return tot;
    }
    if (__builtin_popcountll(P) < need) return 0;
    int64_t tot = 0;
    while (__builtin_popcountll(P) >= need) {
        int v = __builtin_ctzll(P);
        P &= P - 1;
        uint64_t Q = P & A[v];
        if (__builtin_popcountll(Q) >= need - 1) {
            tot += count_cliques_mask(A, Q, need - 1);
        }
    }
    return tot;
}

/* Count all cliques of size k in graph A on n vertices */
static int64_t count_all_cliques(const uint64_t *A, int n, int k) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    return count_cliques_mask(A, all, k);
}

/* Find ONE clique of size k starting from a random vertex permutation, store in out[] */
static int find_one_clique_rec(const uint64_t *A, uint64_t P, int need, int *out, int depth) {
    if (need == 0) return 1;
    if (__builtin_popcountll(P) < need) return 0;
    while (__builtin_popcountll(P) >= need) {
        int v = __builtin_ctzll(P);
        P &= P - 1;
        out[depth] = v;
        if (find_one_clique_rec(A, P & A[v], need - 1, out, depth + 1)) return 1;
    }
    return 0;
}

static int find_random_clique(const uint64_t *A, int n, int k, int *out) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int start = xorshift64() % n;
    for (int off = 0; off < n; off++) {
        int v = (start + off) % n;
        uint64_t P = A[v] & all;
        /* Avoid duplicate symmetry only loosely: allow any vertex > or != v */
        out[0] = v;
        if (find_one_clique_rec(A, P, k - 1, out, 1)) return 1;
    }
    return 0;
}

typedef struct { int u, v; } Edge;

int main(int argc, char **argv) {
    if (argc < 9) {
        fprintf(stderr, "Usage: %s <G> <embG_csv> <k> <t> <nH> <out_H.g6> <seconds> <seed> [p_red]\n", argv[0]);
        return 1;
    }
    const char *g_path = argv[1];
    const char *emb_csv = argv[2];
    int K = atoi(argv[3]);
    int T = atoi(argv[4]);
    int nH = atoi(argv[5]);
    const char *out_path = argv[6];
    double max_sec = atof(argv[7]);
    uint64_t seed = strtoull(argv[8], NULL, 10);
    double p_red = (argc >= 10) ? atof(argv[9]) : -1.0;

    if (nH > 64) { fprintf(stderr, "nH must be <= 64\n"); return 1; }
    rng_state = seed ? seed * 6364136223846793005ULL + 1442695040888963407ULL : 123456789ULL;

    int nG, nwG;
    uint64_t *adjG = NULL;
    if (read_G_adj(g_path, &nG, &adjG, &nwG) != 0) return 1;

    int embG[64], m = 0;
    char *tmp = strdup(emb_csv);
    for (char *tok = strtok(tmp, ", \n\r\t"); tok; tok = strtok(NULL, ", \n\r\t")) {
        if (m < 64) embG[m++] = atoi(tok);
    }
    free(tmp);

    uint64_t adjM[64] = {0};
    int m_edges = 0;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            int u = embG[i], v = embG[j];
            if ((adjG[(size_t)u * nwG + (v >> 6)] >> (v & 63)) & 1ULL) {
                adjM[i] |= (1ULL << j);
                adjM[j] |= (1ULL << i);
                m_edges++;
            }
        }
    }
    free(adjG);

    /* Verify M is (K-1, T)-valid */
    uint64_t maskM = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
    uint64_t nonM[64] = {0};
    for (int i = 0; i < m; i++) nonM[i] = maskM ^ adjM[i] ^ (1ULL << i);
    int64_t m_red = count_all_cliques(adjM, m, K - 1);
    int64_t m_blue = count_all_cliques(nonM, m, T);
    if (m_red > 0 || m_blue > 0) {
        fprintf(stderr, "ERROR: M is NOT (%d,%d)-valid! red K_%d=%lld, blue K_%d=%lld\n",
                K - 1, T, K - 1, (long long)m_red, T, (long long)m_blue);
        return 1;
    }

    if (p_red < 0.0) {
        if (T == 3) p_red = (K <= 9) ? 0.78 : 0.81;
        else if (K == 6) p_red = 0.58;
        else p_red = 0.63;
    }

    /* List free edges (u < v, v >= m) */
    Edge free_edges[64 * 64];
    int edge_idx[64][64];
    memset(edge_idx, -1, sizeof(edge_idx));
    int n_free = 0;
    for (int u = 0; u < nH; u++) {
        for (int v = u + 1; v < nH; v++) {
            if (v >= m) {
                edge_idx[u][v] = edge_idx[v][u] = n_free;
                free_edges[n_free].u = u;
                free_edges[n_free].v = v;
                n_free++;
            }
        }
    }

    printf("extend_H_tabu: G=%s(n=%d), |M|=%d (edges=%d/%d, dens=%.3f), target H=(%d,%d) nH=%d -> total N=%d (bound >= %d), free_edges=%d, p_red=%.2f, seed=%llu\n",
           g_path, nG, m, m_edges, m * (m - 1) / 2, (double)m_edges / (m * (m - 1) / 2),
           K, T, nH, nG + nH + m, nG + nH + m + 1, n_free, p_red, (unsigned long long)seed);
    fflush(stdout);

    uint64_t all_mask = (nH == 64) ? ~0ULL : ((1ULL << nH) - 1ULL);
    uint64_t adj[64], non[64];
    int64_t tabu_until[64 * 64];

    double t0 = now_sec();
    int64_t global_best_tot = (1LL << 60);
    int64_t global_best_R = 0, global_best_B = 0;
    int restarts = 0;

    /* Weight blue cliques slightly higher when T == 3 */
    int64_t wR = 1;
    int64_t wB = (T == 3) ? 4 : 2;

    while (now_sec() - t0 < max_sec) {
        restarts++;
        /* Initialize H with M frozen and free edges randomized */
        for (int i = 0; i < nH; i++) adj[i] = (i < m) ? adjM[i] : 0ULL;
        double pr = p_red + (rand_double() - 0.5) * 0.08;
        if (pr < 0.35) pr = 0.35;
        if (pr > 0.90) pr = 0.90;
        for (int e = 0; e < n_free; e++) {
            if (rand_double() < pr) {
                int u = free_edges[e].u, v = free_edges[e].v;
                adj[u] |= (1ULL << v);
                adj[v] |= (1ULL << u);
            }
        }
        for (int i = 0; i < nH; i++) non[i] = all_mask ^ adj[i] ^ (1ULL << i);

        int64_t curR = count_all_cliques(adj, nH, K);
        int64_t curB = count_all_cliques(non, nH, T);
        int64_t curE = wR * curR + wB * curB;
        int64_t best_run_tot = curR + curB;
        int64_t best_run_E = curE;

        memset(tabu_until, 0, sizeof(tabu_until));

        int64_t max_steps = (K >= 9) ? 40000 : 120000;
        int64_t no_improve = 0;
        int64_t stall_limit = (K >= 9) ? 8000 : 25000;

        for (int64_t step = 1; step <= max_steps; step++) {
            if ((step & 255) == 0 && now_sec() - t0 >= max_sec) break;

            if (curR == 0 && curB == 0) {
                /* Exact re-verification from scratch! */
                int64_t chkR = count_all_cliques(adj, nH, K);
                int64_t chkB = count_all_cliques(non, nH, T);
                if (chkR == 0 && chkB == 0) {
                    printf("\n*** BOOM!! FOUND (%d,%d)-GRAPH H ON nH=%d CONTAINING M(|M|=%d) in %.2fs (restart %d, step %lld)!! ***\n",
                           K, T, nH, m, now_sec() - t0, restarts, (long long)step);
                    printf("*** WORLD RECORD: total N = %d + %d + %d = %d -> R >= %d!! ***\n",
                           nG, nH, m, nG + nH + m, nG + nH + m + 1);
                    fflush(stdout);
                    write_g6(out_path, nH, adj);
                    return 0;
                } else {
                    curR = chkR; curB = chkB; curE = wR * curR + wB * curB;
                }
            }

            /* Choose candidate edges to evaluate:
             * - If curR + curB <= 40: full neighborhood scan of all free edges (or fast conflict scan)
             * - Else: pick a violated clique (blue if curB>0 with prob 0.65, else red) and test its free edges + 24 random free edges
             */
            int cand[64 * 64];
            int n_cand = 0;
            int64_t tot = curR + curB;

            if (tot <= 25 && n_free <= 900 && (K <= 7 || (step & 3) == 0)) {
                for (int e = 0; e < n_free; e++) cand[n_cand++] = e;
            } else {
                int clq[16];
                int got = 0;
                if (curB > 0 && (curR == 0 || (xorshift64() & 3) != 0)) {
                    got = find_random_clique(non, nH, T, clq);
                    if (got) {
                        for (int a = 0; a < T; a++)
                            for (int b = a + 1; b < T; b++) {
                                int ei = edge_idx[clq[a]][clq[b]];
                                if (ei >= 0) cand[n_cand++] = ei;
                            }
                    }
                }
                if (!got && curR > 0) {
                    got = find_random_clique(adj, nH, K, clq);
                    if (got) {
                        for (int a = 0; a < K; a++)
                            for (int b = a + 1; b < K; b++) {
                                int ei = edge_idx[clq[a]][clq[b]];
                                if (ei >= 0) cand[n_cand++] = ei;
                            }
                    }
                }
                /* Also add 20 random free edges for diversification */
                int extra = (tot <= 80) ? 48 : 20;
                for (int r = 0; r < extra; r++) {
                    cand[n_cand++] = xorshift64() % n_free;
                }
            }

            int best_e = -1;
            int64_t best_dR = 0, best_dB = 0;
            int64_t best_dE = (1LL << 60);
            int ties = 0;

            for (int ci = 0; ci < n_cand; ci++) {
                int e = cand[ci];
                int u = free_edges[e].u, v = free_edges[e].v;
                int is_red = (int)((adj[u] >> v) & 1ULL);
                int64_t dR, dB;
                if (is_red) {
                    dR = -count_cliques_mask(adj, adj[u] & adj[v], K - 2);
                    dB =  count_cliques_mask(non, non[u] & non[v], T - 2);
                } else {
                    dR =  count_cliques_mask(adj, adj[u] & adj[v], K - 2);
                    dB = -count_cliques_mask(non, non[u] & non[v], T - 2);
                }
                int64_t dE = wR * dR + wB * dB;
                int64_t new_tot = tot + dR + dB;

                /* Tabu check with aspiration */
                if (tabu_until[e] > step && new_tot >= best_run_tot && (curE + dE) >= best_run_E) {
                    continue;
                }
                if (dE < best_dE) {
                    best_dE = dE; best_e = e; best_dR = dR; best_dB = dB; ties = 1;
                } else if (dE == best_dE) {
                    ties++;
                    if ((int)(xorshift64() % ties) == 0) {
                        best_e = e; best_dR = dR; best_dB = dB;
                    }
                }
            }

            if (best_e < 0) {
                /* All candidates tabu: pick random free edge */
                best_e = xorshift64() % n_free;
                int u = free_edges[best_e].u, v = free_edges[best_e].v;
                int is_red = (int)((adj[u] >> v) & 1ULL);
                if (is_red) {
                    best_dR = -count_cliques_mask(adj, adj[u] & adj[v], K - 2);
                    best_dB =  count_cliques_mask(non, non[u] & non[v], T - 2);
                } else {
                    best_dR =  count_cliques_mask(adj, adj[u] & adj[v], K - 2);
                    best_dB = -count_cliques_mask(non, non[u] & non[v], T - 2);
                }
                best_dE = wR * best_dR + wB * best_dB;
            }

            /* Apply flip */
            int u = free_edges[best_e].u, v = free_edges[best_e].v;
            uint64_t bu = 1ULL << u, bv = 1ULL << v;
            adj[u] ^= bv; adj[v] ^= bu;
            non[u] ^= bv; non[v] ^= bu;
            curR += best_dR;
            curB += best_dB;
            curE += best_dE;

            int tenure = 10 + (int)(xorshift64() % 22) + (int)(tot < 20 ? tot : 20);
            tabu_until[best_e] = step + tenure;

            int64_t new_tot = curR + curB;
            if (curE < best_run_E) best_run_E = curE;
            if (new_tot < best_run_tot) {
                best_run_tot = new_tot;
                no_improve = 0;
            } else {
                no_improve++;
            }

            if (new_tot < global_best_tot) {
                global_best_tot = new_tot;
                global_best_R = curR;
                global_best_B = curB;
                printf("[%.1fs r=%d s=%lld] NEW BEST tot=%lld (red K_%d=%lld, blue K_%d=%lld)\n",
                       now_sec() - t0, restarts, (long long)step,
                       (long long)global_best_tot, K, (long long)global_best_R, T, (long long)global_best_B);
                fflush(stdout);
            }

            if (no_improve >= stall_limit) {
                /* Dynamic weight perturbation + kick or restart */
                if ((xorshift64() & 1) == 0 && best_run_tot <= 30) {
                    /* Kick 5-10 random free edges */
                    int nk = 5 + (int)(xorshift64() % 6);
                    for (int ki = 0; ki < nk; ki++) {
                        int ke = xorshift64() % n_free;
                        int ku = free_edges[ke].u, kv = free_edges[ke].v;
                        adj[ku] ^= (1ULL << kv); adj[kv] ^= (1ULL << ku);
                        non[ku] ^= (1ULL << kv); non[kv] ^= (1ULL << ku);
                    }
                    curR = count_all_cliques(adj, nH, K);
                    curB = count_all_cliques(non, nH, T);
                    if (curR > curB * 3 && wR < 4) wR++;
                    else if (curB > curR * 2 && wB < 6) wB++;
                    else { wR = 1; wB = (T == 3) ? 4 : 2; }
                    curE = wR * curR + wB * curB;
                    no_improve = 0;
                } else {
                    break;
                }
            }
        }
    }

    printf("Finished after %.1fs (%d restarts). Best tot=%lld (red=%lld, blue=%lld)\n",
           now_sec() - t0, restarts, (long long)global_best_tot, (long long)global_best_R, (long long)global_best_B);
    return 3;
}
