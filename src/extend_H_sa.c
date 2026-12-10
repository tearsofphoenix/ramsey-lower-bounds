/*
 * extend_H_sa.c - Ultra-fast 64-bit bitset Simulated Annealing H-extender
 *
 * Freezes induced subgraph M on vertices {0..m-1} (extracted from G via embG_csv)
 * and runs Metropolis-Hastings Simulated Annealing with geometric cooling,
 * reheating, and optional warm-start from an existing .g6 graph on <= nH vertices.
 *
 * Usage:
 *   ./extend_H_sa <G> <embG_csv> <k> <t> <nH> <out_H.g6> <seconds> <seed> [warm.g6]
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

static int64_t count_all_cliques(const uint64_t *A, int n, int k) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    return count_cliques_mask(A, all, k);
}

typedef struct { int u, v; } Edge;

int main(int argc, char **argv) {
    if (argc < 9) {
        fprintf(stderr, "Usage: %s <G> <embG_csv> <k> <t> <nH> <out_H.g6> <seconds> <seed> [warm.g6]\n", argv[0]);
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
    const char *warm_path = (argc >= 10 && argv[9][0] != '\0') ? argv[9] : NULL;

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

    uint64_t maskM = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
    uint64_t nonM[64] = {0};
    for (int i = 0; i < m; i++) nonM[i] = maskM ^ adjM[i] ^ (1ULL << i);
    if (count_all_cliques(adjM, m, K - 1) > 0 || count_all_cliques(nonM, m, T) > 0) {
        fprintf(stderr, "ERROR: M is NOT (%d,%d)-valid!\n", K - 1, T);
        return 1;
    }

    uint64_t warm_adj[64] = {0};
    int n_warm = 0;
    if (warm_path) {
        int nwW;
        uint64_t *wbuf = NULL;
        if (read_G_adj(warm_path, &n_warm, &wbuf, &nwW) == 0 && n_warm <= nH) {
            for (int i = 0; i < n_warm; i++) warm_adj[i] = wbuf[(size_t)i * nwW];
            free(wbuf);
            /* Sanity check prefix 0..m-1 matches M */
            int match = 1;
            for (int i = 0; i < m; i++)
                if ((warm_adj[i] & maskM) != adjM[i]) { match = 0; break; }
            if (!match) {
                fprintf(stderr, "Note: warm graph prefix 0..m-1 differs from M; copying free edges only.\n");
            }
        } else {
            if (wbuf) free(wbuf);
            n_warm = 0;
        }
    }

    Edge free_edges[64 * 64];
    int n_free = 0;
    for (int u = 0; u < nH; u++)
        for (int v = u + 1; v < nH; v++)
            if (v >= m) { free_edges[n_free].u = u; free_edges[n_free].v = v; n_free++; }

    double p_red = (T == 3) ? ((K <= 9) ? 0.78 : 0.81) : ((K == 6) ? 0.58 : 0.63);
    printf("extend_H_sa: G=%s(n=%d), |M|=%d(dens=%.3f), H=(%d,%d) nH=%d -> N=%d(>=%d), free=%d, warm=%d, seed=%llu\n",
           g_path, nG, m, (double)m_edges / (m * (m - 1) / 2), K, T, nH,
           nG + nH + m, nG + nH + m + 1, n_free, n_warm, (unsigned long long)seed);
    fflush(stdout);

    uint64_t all_mask = (nH == 64) ? ~0ULL : ((1ULL << nH) - 1ULL);
    uint64_t adj[64], non[64], best_adj[64];

    double t0 = now_sec();
    int64_t global_best_tot = (1LL << 60);
    int64_t global_best_R = 0, global_best_B = 0;
    int restarts = 0;
    double wR = 1.0;
    double wB = (argc >= 11) ? atof(argv[10]) : ((T == 3) ? 1.3 : 1.3);
    int64_t cycle_steps = (argc >= 12) ? atoll(argv[11]) : ((K <= 7) ? 3000000LL : 1200000LL);
    double T_hi = 1.8;
    double T_lo = 0.14;

    while (now_sec() - t0 < max_sec) {
        restarts++;
        for (int i = 0; i < nH; i++) adj[i] = (i < m) ? adjM[i] : 0ULL;

        int from_best = 0;
        if (n_warm > 0 && restarts == 1) {
            for (int e = 0; e < n_free; e++) {
                int u = free_edges[e].u, v = free_edges[e].v;
                int bit = (u < n_warm && v < n_warm) ? (int)((warm_adj[u] >> v) & 1ULL) : ((rand_double() < p_red) ? 1 : 0);
                if (bit) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
            }
        } else if (restarts > 1 && global_best_tot <= 12 && (restarts & 1) == 0) {
            /* Perturb global best slightly and reheat in golden zone! */
            memcpy(adj, best_adj, sizeof(adj));
            int nk = 3 + (int)(xorshift64() % 10);
            for (int i = 0; i < nk; i++) {
                int e = xorshift64() % n_free;
                int u = free_edges[e].u, v = free_edges[e].v;
                adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            }
            from_best = 1;
        } else {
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

        double temp = from_best ? 0.65 : T_hi;
        double alpha = pow(T_lo / temp, 1.0 / (double)cycle_steps);

        for (int64_t step = 1; step <= cycle_steps; step++) {
            if ((step & 4095) == 0 && now_sec() - t0 >= max_sec) break;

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
            if (dE <= 0.0) {
                accept = 1;
            } else if (dE < 18.0 * temp) {
                if (rand_double() < exp(-dE / temp)) accept = 1;
            }

            if (accept) {
                uint64_t bu = 1ULL << u, bv = 1ULL << v;
                adj[u] ^= bv; adj[v] ^= bu;
                non[u] ^= bv; non[v] ^= bu;
                curR += dR;
                curB += dB;

                int64_t tot = curR + curB;
                if (tot < global_best_tot) {
                    global_best_tot = tot;
                    global_best_R = curR;
                    global_best_B = curB;
                    memcpy(best_adj, adj, sizeof(adj));
                    printf("[%.2fs r=%d s=%lld T=%.3f] NEW BEST tot=%lld (red K_%d=%lld, blue K_%d=%lld)\n",
                           now_sec() - t0, restarts, (long long)step, temp,
                           (long long)tot, K, (long long)curR, T, (long long)curB);
                    fflush(stdout);
                }

                if (curR == 0 && curB == 0) {
                    int64_t chkR = count_all_cliques(adj, nH, K);
                    int64_t chkB = count_all_cliques(non, nH, T);
                    if (chkR == 0 && chkB == 0) {
                        printf("\n*** BOOM!! FOUND (%d,%d)-GRAPH H ON nH=%d CONTAINING M(|M|=%d) in %.2fs (r=%d s=%lld)!! ***\n",
                               K, T, nH, m, now_sec() - t0, restarts, (long long)step);
                        printf("*** WORLD RECORD: total N = %d + %d + %d = %d -> R >= %d!! ***\n",
                               nG, nH, m, nG + nH + m, nG + nH + m + 1);
                        fflush(stdout);
                        write_g6(out_path, nH, adj);
                        return 0;
                    } else {
                        curR = chkR; curB = chkB;
                    }
                }
            }

            temp *= alpha;
        }
    }

    printf("Finished after %.1fs (%d restarts). Best tot=%lld (red=%lld, blue=%lld)\n",
           now_sec() - t0, restarts, (long long)global_best_tot, (long long)global_best_R, (long long)global_best_B);
    return 3;
}
