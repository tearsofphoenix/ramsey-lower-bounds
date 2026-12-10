/*
 * hit_solver.c — Fast NuMVC / Dynamic-Weighted Tabu Minimum Hitting Set solver
 * for circulant translation-orbit template files (.tmpls).
 *
 * Each hyperedge is (k, b) for k in 0..K-1, b in 0..N-1:
 *   vertices = { (b + tmpl[k][j]) mod N : j = 0..T-1 }.
 * Note: handles duplicate vertices if any (templates are distinct residues).
 *
 * Usage:
 *   ./hit_solver file.tmpls target_k seed time_sec out_del.txt [init_del.txt]
 *   (if target_k == 0, starts from greedy and auto-descends k -> k-1 -> ...!)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 640
#define MAXT 40

static int N, T, K;
static long M; /* M = K * N hyperedges */
static uint16_t *tmpls; /* K * T */

/* Per-hyperedge state */
static uint8_t *hit_cnt;   /* how many v in D hit edge e */
static uint16_t *uniq_v;   /* XOR of all v in D hitting edge e (equals unique v when hit_cnt==1) */
static uint32_t *ew;       /* dynamic weight of edge e */
static int *unhit_list;    /* dense list of currently unhit edges */
static int *unhit_pos;     /* position in unhit_list, or -1 if hit */
static int n_unhit;

/* Per-vertex state */
static uint8_t inD[MAXN];
static int64_t gain[MAXN]; /* weighted gain if added (v not in D), or weighted loss if removed (v in D) */
static long age[MAXN];     /* last step vertex was flipped */
static int D_list[MAXN], D_pos[MAXN], cur_k;

static uint64_t rng_s = 1;
static inline uint64_t rnd(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_s = x;
}

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static inline void unhit_add(int e) {
    unhit_pos[e] = n_unhit;
    unhit_list[n_unhit++] = e;
}

static inline void unhit_rem(int e) {
    int p = unhit_pos[e];
    int last = unhit_list[--n_unhit];
    unhit_list[p] = last;
    unhit_pos[last] = p;
    unhit_pos[e] = -1;
}

/* Add vertex v to D, updating hit_cnt, uniq_v, unhit_list, and gain[] */
static void add_v(int v) {
    inD[v] = 1;
    D_pos[v] = cur_k;
    D_list[cur_k++] = v;

    /* For every hyperedge containing v: k in 0..K-1, j in 0..T-1, b = (v - tmpl[k][j]) mod N */
    for (int k = 0; k < K; k++) {
        const uint16_t *tv = tmpls + (size_t)k * T;
        int base = k * N;
        for (int j = 0; j < T; j++) {
            int b = v - (int)tv[j];
            if (b < 0) b += N;
            int e = base + b;
            uint8_t c = hit_cnt[e];
            uint32_t w = ew[e];
            if (c == 0) {
                /* 0 -> 1: e becomes hit uniquely by v */
                unhit_rem(e);
                uniq_v[e] = (uint16_t)v;
                /* Every u in e (u != v) loses w from its cover gain; v's loss becomes +w (handled by setting gain[v] below? Wait: gain[v] starts at its pre-add cover gain, which already includes w! Let's update ALL u != v: gain[u] -= w, and keep gain[v] unchanged because v's loss equals v's pre-add gain!) */
                for (int jj = 0; jj < T; jj++) {
                    if (jj == j) continue;
                    int u = b + (int)tv[jj]; if (u >= N) u -= N;
                    gain[u] -= w;
                }
            } else if (c == 1) {
                /* 1 -> 2: previous unique hitter u0 is no longer uniquely responsible for e */
                int u0 = (int)uniq_v[e];
                gain[u0] -= w;
                uniq_v[e] ^= (uint16_t)v;
            } else {
                uniq_v[e] ^= (uint16_t)v;
            }
            hit_cnt[e] = c + 1;
        }
    }
}

/* Remove vertex v from D, updating hit_cnt, uniq_v, unhit_list, and gain[] */
static void rem_v(int v) {
    inD[v] = 0;
    int p = D_pos[v];
    int last = D_list[--cur_k];
    D_list[p] = last;
    D_pos[last] = p;
    D_pos[v] = -1;

    for (int k = 0; k < K; k++) {
        const uint16_t *tv = tmpls + (size_t)k * T;
        int base = k * N;
        for (int j = 0; j < T; j++) {
            int b = v - (int)tv[j];
            if (b < 0) b += N;
            int e = base + b;
            uint8_t c = hit_cnt[e];
            uint32_t w = ew[e];
            uniq_v[e] ^= (uint16_t)v;
            if (c == 1) {
                /* 1 -> 0: e becomes unhit; every u != v gains w; v's cover gain equals its old loss */
                unhit_add(e);
                for (int jj = 0; jj < T; jj++) {
                    if (jj == j) continue;
                    int u = b + (int)tv[jj]; if (u >= N) u -= N;
                    gain[u] += w;
                }
            } else if (c == 2) {
                /* 2 -> 1: remaining hitter u0 becomes uniquely responsible for e */
                int u0 = (int)uniq_v[e];
                gain[u0] += w;
            }
            hit_cnt[e] = c - 1;
        }
    }
}

/* Full recompute of gain[] & unhit_list from scratch (for init & periodic weight scaling) */
static void rebuild_state(void) {
    n_unhit = 0;
    memset(gain, 0, sizeof(gain));
    for (long e = 0; e < M; e++) {
        unhit_pos[e] = -1;
        uint8_t c = hit_cnt[e];
        uint32_t w = ew[e];
        if (c == 0) {
            unhit_add((int)e);
            int k = (int)(e / N);
            int b = (int)(e % N);
            const uint16_t *tv = tmpls + (size_t)k * T;
            for (int j = 0; j < T; j++) {
                int u = b + (int)tv[j]; if (u >= N) u -= N;
                gain[u] += w;
            }
        } else if (c == 1) {
            gain[uniq_v[e]] += w;
        }
    }
}

static void save_del(const char *path) {
    int tmp[MAXN];
    memcpy(tmp, D_list, cur_k * sizeof(int));
    for (int i = 1; i < cur_k; i++) {
        int x = tmp[i], j = i - 1;
        while (j >= 0 && tmp[j] > x) { tmp[j + 1] = tmp[j]; j--; }
        tmp[j + 1] = x;
    }
    char tpath[512];
    snprintf(tpath, sizeof(tpath), "%s.tmp", path);
    FILE *f = fopen(tpath, "w");
    if (!f) return;
    for (int i = 0; i < cur_k; i++) fprintf(f, "%d%s", tmp[i], i + 1 == cur_k ? "\n" : ",");
    fclose(f);
    rename(tpath, path);
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s file.tmpls target_k seed time_sec out_del.txt [init_del.txt]\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror(argv[1]); return 2; }
    if (fscanf(f, "%d %d %d", &N, &T, &K) != 3) { fprintf(stderr, "bad header\n"); return 2; }
    M = (long)K * N;
    tmpls = malloc((size_t)K * T * sizeof(uint16_t));
    for (int k = 0; k < K; k++)
        for (int j = 0; j < T; j++) {
            unsigned x;
            if (fscanf(f, "%u", &x) != 1) { fprintf(stderr, "bad data\n"); return 2; }
            tmpls[(size_t)k * T + j] = (uint16_t)x;
        }
    fclose(f);

    int target_k = atoi(argv[2]);
    uint64_t seed = strtoull(argv[3], NULL, 10);
    rng_s = seed * 0x9E3779B97F4A7C15ULL + 0xBF58476D1CE4E5B9ULL;
    if (!rng_s) rng_s = 1;
    double time_limit = atof(argv[4]);
    const char *out_path = argv[5];
    const char *init_path = (argc >= 7) ? argv[6] : NULL;

    hit_cnt = calloc(M, sizeof(uint8_t));
    uniq_v = calloc(M, sizeof(uint16_t));
    ew = malloc(M * sizeof(uint32_t));
    unhit_list = malloc(M * sizeof(int));
    unhit_pos = malloc(M * sizeof(int));
    for (long e = 0; e < M; e++) ew[e] = 1;
    memset(inD, 0, sizeof(inD));
    memset(age, 0, sizeof(age));
    for (int i = 0; i < MAXN; i++) D_pos[i] = -1;
    cur_k = 0;
    rebuild_state();

    double t0 = wall_sec();

    if (init_path) {
        FILE *inf = fopen(init_path, "r");
        if (!inf) { perror(init_path); return 2; }
        int v;
        while (fscanf(inf, "%d", &v) == 1) {
            if (v >= 0 && v < N && !inD[v]) add_v(v);
            int ch = fgetc(inf);
            if (ch == EOF) break;
        }
        fclose(inf);
    } else {
        /* Randomized greedy initialization */
        while (n_unhit > 0) {
            int64_t best_g = -1;
            int best_cands[MAXN], nc = 0;
            for (int v = 0; v < N; v++) {
                if (inD[v]) continue;
                if (gain[v] > best_g) { best_g = gain[v]; nc = 0; best_cands[nc++] = v; }
                else if (gain[v] == best_g) best_cands[nc++] = v;
            }
            int pick = best_cands[rnd() % nc];
            add_v(pick);
        }
    }

    int best_k = 1000000;
    if (n_unhit == 0) {
        best_k = cur_k;
        save_del(out_path);
        fprintf(stderr, "INIT VALID |D|=%d => n_keep=%d (R>=%d) %.2fs\n",
                best_k, N - best_k, N - best_k + 1, wall_sec() - t0);
    }

    /* Drop down to target_k (or cur_k - 1 if target_k == 0) */
    int want_k = (target_k > 0) ? target_k : (cur_k - 1);
    while (cur_k > want_k) {
        int best_u = D_list[0];
        for (int i = 1; i < cur_k; i++) {
            int u = D_list[i];
            if (gain[u] < gain[best_u]) best_u = u;
        }
        rem_v(best_u);
    }

    int best_unhit = n_unhit;
    long steps = 0;
    double next_log = t0 + 10.0;
    long w_updates = 0;

    while (1) {
        if (n_unhit == 0) {
            if (cur_k < best_k) {
                best_k = cur_k;
                save_del(out_path);
                fprintf(stderr, "  [SOLVED!] |D|=%d => n_keep=%d (R>=%d) step=%ld %.2fs\n",
                        best_k, N - best_k, N - best_k + 1, steps, wall_sec() - t0);
                fflush(stderr);
            }
            if (target_k > 0 && best_k <= target_k) break;
            /* Descend by 1 vertex! */
            int best_u = D_list[0];
            for (int i = 1; i < cur_k; i++) {
                int u = D_list[i];
                if (gain[u] < gain[best_u] || (gain[u] == gain[best_u] && age[u] < age[best_u]))
                    best_u = u;
            }
            rem_v(best_u);
            best_unhit = n_unhit;
            continue;
        }

        steps++;
        if ((steps & 1023) == 0) {
            double now = wall_sec();
            if (now - t0 >= time_limit) break;
            if (now >= next_log) {
                fprintf(stderr, "step=%ld (%.0f/s) cur_k=%d best_k=%d(n=%d) unhit=%d best_u=%d wupd=%ld %.1fs\n",
                        steps, steps / (now - t0), cur_k, best_k, N - best_k, n_unhit, best_unhit, w_updates, now - t0);
                next_log = now + 10.0;
            }
        }

        /* NuMVC / FastVC 1-swap step:
         * 1. Choose u_out in D with minimum loss (gain[u]), using BMS (sample 32 or full scan since cur_k <= 120) */
        int u_out = -1;
        int64_t best_loss = (1LL << 60);
        for (int i = 0; i < cur_k; i++) {
            int u = D_list[i];
            if (age[u] + 3 > steps) continue; /* short tabu */
            if (gain[u] < best_loss || (gain[u] == best_loss && age[u] < age[u_out])) {
                best_loss = gain[u];
                u_out = u;
            }
        }
        if (u_out < 0) u_out = D_list[rnd() % cur_k];

        /* 2. Remove u_out */
        rem_v(u_out);
        age[u_out] = steps;

        /* 3. Pick a random unhit hyperedge e and choose best v_in in e maximizing gain[v_in] */
        int e_rand = unhit_list[rnd() % n_unhit];
        int ek = e_rand / N;
        int eb = e_rand % N;
        const uint16_t *tv = tmpls + (size_t)ek * T;
        int v_in = -1;
        int64_t best_g = -(1LL << 60);
        for (int j = 0; j < T; j++) {
            int v = eb + (int)tv[j]; if (v >= N) v -= N;
            if (inD[v] || v == u_out) continue;
            if (gain[v] > best_g || (gain[v] == best_g && age[v] < age[v_in])) {
                best_g = gain[v];
                v_in = v;
            }
        }
        if (v_in < 0) v_in = u_out;

        /* 4. Add v_in */
        add_v(v_in);
        age[v_in] = steps;

        if (n_unhit < best_unhit) best_unhit = n_unhit;

        /* 5. Dynamic edge weight update (PAWS/NuMVC): increment weights of all currently unhit edges */
        if (n_unhit > 0) {
            w_updates++;
            int max_upd = n_unhit < 64 ? n_unhit : 64;
            if (n_unhit <= 64) {
                for (int i = 0; i < n_unhit; i++) {
                    int e = unhit_list[i];
                    ew[e]++;
                    int kk = e / N, bb = e % N;
                    const uint16_t *tt = tmpls + (size_t)kk * T;
                    for (int j = 0; j < T; j++) {
                        int u = bb + (int)tt[j]; if (u >= N) u -= N;
                        gain[u]++;
                    }
                }
            } else {
                for (int i = 0; i < max_upd; i++) {
                    int e = unhit_list[rnd() % n_unhit];
                    ew[e]++;
                    int kk = e / N, bb = e % N;
                    const uint16_t *tt = tmpls + (size_t)kk * T;
                    for (int j = 0; j < T; j++) {
                        int u = bb + (int)tt[j]; if (u >= N) u -= N;
                        gain[u]++;
                    }
                }
            }
            /* Periodic weight decay to avoid overflow and forget stale traps */
            if ((w_updates & 8191) == 0) {
                for (long e = 0; e < M; e++) ew[e] = (ew[e] >> 1) + 1;
                rebuild_state();
            }
        }
    }

    fprintf(stderr, "DONE best_k=%d => n_keep=%d (R>=%d) steps=%ld %.2fs\n",
            best_k, N - best_k, N - best_k + 1, steps, wall_sec() - t0);
    return 0;
}
