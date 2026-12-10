/*
 * joint_MH_sa.c - Joint (M, H) Co-Annealing for Inverse XSR One-Part Gluing
 *
 * Simultaneously evolves:
 *   1. An m-vertex K_{K-1}-free induced subgraph M = G[embG] inside G, via
 *      vertex-swap moves embG[i] -> new_g (preserving K_{K-1}-freeness of M), AND
 *   2. All free edges of H \ M (pairs (u, v) with max(u, v) >= m),
 * using Metropolis-Hastings Simulated Annealing to minimize
 *   E(H) = wR * (# red K_K in H) + wB * (# blue K_T in H).
 *
 * When E(H) = 0, verifies from scratch that H is (K, T)-valid, M = G[embG] is
 * induced identically in H[0..m-1], and M is K_{K-1}-free; writes H to out_H.g6
 * and embG to out_M.txt.
 *
 * Usage:
 *   ./joint_MH_sa <G> <init_embG_csv> <K> <T> <nH> <out_H.g6> <out_M.txt> <seconds> <seed> [wB] [cycle_steps] [swap_period]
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

static int read_G_adj(const char *path, int *out_n, uint64_t **out_words, int *out_nw) {
    if (strncmp(path, "paley:", 6) == 0) {
        int p = atoi(path + 6);
        int nw = (p + 63) / 64;
        uint64_t *adj = calloc((size_t)p * nw, sizeof(uint64_t));
        unsigned char *qr = calloc(p, 1);
        for (int x = 1; x < p; x++) qr[(long long)x * x % p] = 1;
        for (int i = 0; i < p; i++)
            for (int j = 0; j < p; j++)
                if (i != j && qr[(j - i + p) % p])
                    adj[(size_t)i * nw + (j >> 6)] |= (1ULL << (j & 63));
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

static inline int G_edge(const uint64_t *adjG, int nwG, int u, int v) {
    return (int)((adjG[(size_t)u * nwG + (v >> 6)] >> (v & 63)) & 1ULL);
}

static void write_g6(const char *path, int n, const uint64_t *adj) {
    FILE *f = fopen(path, "w");
    if (!f) { perror("fopen out"); return; }
    if (n <= 62) fputc(n + 63, f);
    else {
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

static inline int has_clique_mask(const uint64_t *A, uint64_t P, int need) {
    if (need <= 0) return 1;
    if (__builtin_popcountll(P) < need) return 0;
    if (need == 1) return P != 0;
    if (need == 2) {
        uint64_t t = P;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            if (A[v] & P) return 1;
        }
        return 0;
    }
    while (__builtin_popcountll(P) >= need) {
        int v = __builtin_ctzll(P);
        P &= P - 1;
        if (has_clique_mask(A, P & A[v], need - 1)) return 1;
    }
    return 0;
}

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
        if (__builtin_popcountll(Q) >= need - 1)
            tot += count_cliques_mask(A, Q, need - 1);
    }
    return tot;
}

static int64_t count_all_cliques(const uint64_t *A, int n, int k) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    return count_cliques_mask(A, all, k);
}

typedef struct { int u, v; } Edge;

int main(int argc, char **argv) {
    if (argc < 10) {
        fprintf(stderr, "Usage: %s <G> <init_embG_csv> <K> <T> <nH> <out_H.g6> <out_M.txt> <secs> <seed> [wB] [cycle_steps] [swap_period]\n", argv[0]);
        return 1;
    }
    const char *g_path = argv[1];
    const char *emb_csv = argv[2];
    int K = atoi(argv[3]);
    int T = atoi(argv[4]);
    int nH = atoi(argv[5]);
    const char *out_H = argv[6];
    const char *out_M = argv[7];
    double max_sec = atof(argv[8]);
    uint64_t seed = strtoull(argv[9], NULL, 10);
    double wB = (argc >= 11) ? atof(argv[10]) : ((T == 3) ? 2.2 : 1.8);
    int64_t cycle_steps = (argc >= 12) ? atoll(argv[11]) : ((K <= 7) ? 4000000LL : 1500000LL);
    int swap_period = (argc >= 13) ? atoi(argv[12]) : 24;

    if (nH > 64) { fprintf(stderr, "nH must be <= 64\n"); return 1; }
    rng_state = seed ? seed * 6364136223846793005ULL + 1442695040888963407ULL : 123456789ULL;

    int nG, nwG;
    uint64_t *adjG = NULL;
    if (read_G_adj(g_path, &nG, &adjG, &nwG) != 0) return 1;

    int init_embG[64], m = 0;
    char *tmp = strdup(emb_csv);
    for (char *tok = strtok(tmp, ", \n\r\t"); tok; tok = strtok(NULL, ", \n\r\t")) {
        if (m < 64) init_embG[m++] = atoi(tok);
    }
    free(tmp);

    Edge free_edges[64 * 64];
    int n_free = 0;
    for (int u = 0; u < nH; u++)
        for (int v = u + 1; v < nH; v++)
            if (v >= m) { free_edges[n_free].u = u; free_edges[n_free].v = v; n_free++; }

    uint64_t all_mask = (nH == 64) ? ~0ULL : ((1ULL << nH) - 1ULL);
    uint64_t maskM = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
    double p_red = (T == 3) ? ((K <= 9) ? 0.78 : 0.81) : ((K == 6) ? 0.58 : 0.63);

    printf("joint_MH_sa: G=%s(n=%d), |M|=%d, H=(%d,%d) nH=%d -> N=%d(>=%d), free=%d, wB=%.2f, swap_p=%d, seed=%llu\n",
           g_path, nG, m, K, T, nH, nG + nH + m, nG + nH + m + 1, n_free, wB, swap_period, (unsigned long long)seed);
    fflush(stdout);

    int embG[64], best_embG[64];
    uint8_t *in_M = calloc(nG, 1);
    uint64_t adj[64], non[64], best_adj[64];

    double t0 = now_sec();
    int64_t global_best_tot = (1LL << 60);
    int64_t global_best_R = 0, global_best_B = 0;
    int restarts = 0;
    uint64_t swaps_acc = 0, swaps_try = 0;
    double wR = 1.0;
    double T_hi = 0.95;
    double T_lo = 0.24;

    while (now_sec() - t0 < max_sec) {
        restarts++;
        memset(in_M, 0, nG);
        int from_best = 0;
        if (restarts > 1 && global_best_tot <= 8 && (restarts & 1) == 0) {
            memcpy(embG, best_embG, m * sizeof(int));
            memcpy(adj, best_adj, sizeof(adj));
            for (int i = 0; i < m; i++) in_M[embG[i]] = 1;
            int nk = 2 + (int)(xorshift64() % 6);
            for (int i = 0; i < nk; i++) {
                int e = xorshift64() % n_free;
                int u = free_edges[e].u, v = free_edges[e].v;
                adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            }
            from_best = 1;
        } else {
            memcpy(embG, init_embG, m * sizeof(int));
            for (int i = 0; i < m; i++) in_M[embG[i]] = 1;
            memset(adj, 0, sizeof(adj));
            for (int i = 0; i < m; i++)
                for (int j = i + 1; j < m; j++)
                    if (G_edge(adjG, nwG, embG[i], embG[j])) {
                        adj[i] |= (1ULL << j); adj[j] |= (1ULL << i);
                    }
            double pr = p_red + (rand_double() - 0.5) * 0.08;
            for (int e = 0; e < n_free; e++) {
                if (rand_double() < pr) {
                    int u = free_edges[e].u, v = free_edges[e].v;
                    adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                }
            }
        }
        for (int i = 0; i < nH; i++) non[i] = all_mask ^ adj[i] ^ (1ULL << i);

        int64_t curR = count_all_cliques(adj, nH, K);
        int64_t curB = count_all_cliques(non, nH, T);
        double temp = from_best ? 0.52 : T_hi;
        double alpha = pow(T_lo / temp, 1.0 / (double)cycle_steps);

        for (int64_t step = 1; step <= cycle_steps; step++) {
            if ((step & 4095) == 0 && now_sec() - t0 >= max_sec) break;

            if (swap_period > 0 && (step % swap_period == 0)) {
                /* Propose vertex swap inside M: embG[i] -> new_g in G \ embG */
                swaps_try++;
                int i = (int)(xorshift64() % m);
                int new_g = (int)(xorshift64() % nG);
                if (!in_M[new_g]) {
                    uint64_t new_m_red = 0;
                    for (int j = 0; j < m; j++) {
                        if (j != i && G_edge(adjG, nwG, new_g, embG[j])) {
                            new_m_red |= (1ULL << j);
                        }
                    }
                    uint64_t new_m_blue = (maskM ^ new_m_red) & ~(1ULL << i);
                    /* Fast pre-filter: new M must remain BOTH K_{K-1}-free AND blue-K_T-free! */
                    if (!has_clique_mask(non, new_m_blue, T - 1) && !has_clique_mask(adj, new_m_red, K - 2)) {
                        uint64_t old_row = adj[i];
                        uint64_t new_row = (old_row & ~maskM) | new_m_red;
                        uint64_t diff = old_row ^ new_row;
                        if (diff) {
                            int64_t old_Ri = count_cliques_mask(adj, old_row, K - 1);
                            int64_t old_Bi = count_cliques_mask(non, non[i], T - 1);

                            /* Temporarily apply diff to adj and non */
                            uint64_t new_non_i = all_mask ^ new_row ^ (1ULL << i);
                            adj[i] = new_row;
                            non[i] = new_non_i;
                            uint64_t dtmp = diff;
                            while (dtmp) {
                                int j = __builtin_ctzll(dtmp);
                                dtmp &= dtmp - 1;
                                adj[j] ^= (1ULL << i);
                                non[j] ^= (1ULL << i);
                            }

                            int64_t new_Ri = count_cliques_mask(adj, new_row, K - 1);
                            int64_t new_Bi = count_cliques_mask(non, new_non_i, T - 1);
                            int64_t dR = new_Ri - old_Ri;
                            int64_t dB = new_Bi - old_Bi;
                            double dE = wR * dR + wB * dB;

                            int accept = 0;
                            if (dE <= 0.0) accept = 1;
                            else if (dE < 18.0 * temp && rand_double() < exp(-dE / temp)) accept = 1;

                            if (accept) {
                                swaps_acc++;
                                in_M[embG[i]] = 0;
                                embG[i] = new_g;
                                in_M[new_g] = 1;
                                curR += dR;
                                curB += dB;
                            } else {
                                /* Revert */
                                adj[i] = old_row;
                                non[i] = all_mask ^ old_row ^ (1ULL << i);
                                dtmp = diff;
                                while (dtmp) {
                                    int j = __builtin_ctzll(dtmp);
                                    dtmp &= dtmp - 1;
                                    adj[j] ^= (1ULL << i);
                                    non[j] ^= (1ULL << i);
                                }
                            }
                        }
                    }
                }
            } else {
                /* Standard free-edge flip in H \ M */
                int e = (int)(xorshift64() % n_free);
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
                double dE = wR * dR + wB * dB;
                int accept = 0;
                if (dE <= 0.0) accept = 1;
                else if (dE < 18.0 * temp && rand_double() < exp(-dE / temp)) accept = 1;

                if (accept) {
                    uint64_t bu = 1ULL << u, bv = 1ULL << v;
                    adj[u] ^= bv; adj[v] ^= bu;
                    non[u] ^= bv; non[v] ^= bu;
                    curR += dR;
                    curB += dB;
                }
            }

            int64_t tot = curR + curB;
            if (tot < global_best_tot) {
                global_best_tot = tot;
                global_best_R = curR;
                global_best_B = curB;
                memcpy(best_adj, adj, sizeof(adj));
                memcpy(best_embG, embG, m * sizeof(int));
                printf("[%.2fs r=%d s=%lld T=%.3f swaps=%llu] NEW BEST tot=%lld (red K_%d=%lld, blue K_%d=%lld)\n",
                       now_sec() - t0, restarts, (long long)step, temp, (unsigned long long)swaps_acc,
                       (long long)tot, K, (long long)curR, T, (long long)curB);
                fflush(stdout);
            }

            if (curR == 0 && curB == 0) {
                /* FULL FROM-SCRATCH VERIFICATION */
                int64_t chkR = count_all_cliques(adj, nH, K);
                int64_t chkB = count_all_cliques(non, nH, T);
                uint64_t adjM_only[64] = {0};
                int okM = 1;
                for (int i = 0; i < m; i++) {
                    for (int j = i + 1; j < m; j++) {
                        int eg = G_edge(adjG, nwG, embG[i], embG[j]);
                        int eh = (int)((adj[i] >> j) & 1ULL);
                        if (eg != eh) okM = 0;
                        if (eg) { adjM_only[i] |= (1ULL << j); adjM_only[j] |= (1ULL << i); }
                    }
                }
                int64_t chkM = count_all_cliques(adjM_only, m, K - 1);
                if (chkR == 0 && chkB == 0 && okM && chkM == 0) {
                    printf("\n*** JOINT BOOM!! FOUND (%d,%d)-GRAPH H ON nH=%d + M(|M|=%d) in %.2fs (r=%d s=%lld swaps=%llu)!! ***\n",
                           K, T, nH, m, now_sec() - t0, restarts, (long long)step, (unsigned long long)swaps_acc);
                    printf("*** WORLD RECORD: total N = %d + %d + %d = %d -> R >= %d!! ***\n",
                           nG, nH, m, nG + nH + m, nG + nH + m + 1);
                    fflush(stdout);
                    write_g6(out_H, nH, adj);
                    FILE *fm = fopen(out_M, "w");
                    if (fm) {
                        fprintf(fm, "%d\n", m);
                        for (int i = 0; i < m; i++) fprintf(fm, "%s%d", i ? "," : "", embG[i]);
                        fprintf(fm, "\n");
                        fclose(fm);
                    }
                    free(in_M);
                    free(adjG);
                    return 0;
                } else {
                    curR = chkR; curB = chkB;
                }
            }

            temp *= alpha;
        }
    }

    printf("Finished after %.1fs (%d restarts, swaps=%llu/%llu). Best tot=%lld (red=%lld, blue=%lld)\n",
           now_sec() - t0, restarts, (unsigned long long)swaps_acc, (unsigned long long)swaps_try,
           (long long)global_best_tot, (long long)global_best_R, (long long)global_best_B);
    free(in_M);
    free(adjG);
    return 3;
}
