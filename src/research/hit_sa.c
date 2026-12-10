/*
 * hit_sa.c — Blazing-fast Simulated Annealing + Breakout Tabu Minimum Hitting Set solver
 * for circulant translation-orbit template files (.tmpls).
 *
 * Uses exact incremental hit_cnt[e] and exact unhit count (NOT noisy edge-weight walks!),
 * evaluating exact delta = loss(u_out) - gain_after_rem(v_in) in O(1) via incremental gain[]!
 *
 * Usage:
 *   ./hit_sa file.tmpls target_k seed time_sec out_del.txt [init_del.txt] [T0=2.5] [T1=0.08]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXN 640
#define MAXT 40

static int N, T, K;
static long M;
static uint16_t *tmpls;

static uint8_t *hit_cnt;
static uint16_t *uniq_v;
static int *unhit_list;
static int *unhit_pos;
static int n_unhit;

static uint8_t inD[MAXN];
static int gain[MAXN]; /* exact unweighted gain (v not in D) or unique loss (v in D) */
static int D_list[MAXN], D_pos[MAXN], cur_k;

static uint64_t rng_s = 1;
static inline uint64_t rnd(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_s = x;
}
static inline double rnd01(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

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

static void add_v(int v) {
    inD[v] = 1;
    D_pos[v] = cur_k;
    D_list[cur_k++] = v;
    for (int k = 0; k < K; k++) {
        const uint16_t *tv = tmpls + (size_t)k * T;
        int base = k * N;
        for (int j = 0; j < T; j++) {
            int b = v - (int)tv[j];
            if (b < 0) b += N;
            int e = base + b;
            uint8_t c = hit_cnt[e];
            if (c == 0) {
                unhit_rem(e);
                uniq_v[e] = (uint16_t)v;
                for (int jj = 0; jj < T; jj++) {
                    if (jj == j) continue;
                    int u = b + (int)tv[jj]; if (u >= N) u -= N;
                    gain[u]--;
                }
            } else if (c == 1) {
                gain[uniq_v[e]]--;
                uniq_v[e] ^= (uint16_t)v;
            } else {
                uniq_v[e] ^= (uint16_t)v;
            }
            hit_cnt[e] = c + 1;
        }
    }
}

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
            uniq_v[e] ^= (uint16_t)v;
            if (c == 1) {
                unhit_add(e);
                for (int jj = 0; jj < T; jj++) {
                    if (jj == j) continue;
                    int u = b + (int)tv[jj]; if (u >= N) u -= N;
                    gain[u]++;
                }
            } else if (c == 2) {
                gain[uniq_v[e]]++;
            }
            hit_cnt[e] = c - 1;
        }
    }
}

static void save_del(const char *path, const int *arr, int len) {
    int tmp[MAXN];
    memcpy(tmp, arr, len * sizeof(int));
    for (int i = 1; i < len; i++) {
        int x = tmp[i], j = i - 1;
        while (j >= 0 && tmp[j] > x) { tmp[j + 1] = tmp[j]; j--; }
        tmp[j + 1] = x;
    }
    char tpath[512];
    snprintf(tpath, sizeof(tpath), "%s.tmp", path);
    FILE *f = fopen(tpath, "w");
    if (!f) return;
    for (int i = 0; i < len; i++) fprintf(f, "%d%s", tmp[i], i + 1 == len ? "\n" : ",");
    fclose(f);
    rename(tpath, path);
}

/* Exact best v_in after removing u_out */
static int best_add_cand(int forbid) {
    int best_v = -1, best_g = -1, ties = 0;
    for (int v = 0; v < N; v++) {
        if (inD[v] || v == forbid) continue;
        if (gain[v] > best_g) { best_g = gain[v]; best_v = v; ties = 1; }
        else if (gain[v] == best_g) { ties++; if (rnd() % ties == 0) best_v = v; }
    }
    return best_v;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s file.tmpls target_k seed time_sec out_del.txt [init_del.txt] [T0=2.0] [T1=0.08]\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror(argv[1]); return 2; }
    if (fscanf(f, "%d %d %d", &N, &T, &K) != 3) return 2;
    M = (long)K * N;
    tmpls = malloc((size_t)K * T * sizeof(uint16_t));
    for (int k = 0; k < K; k++)
        for (int j = 0; j < T; j++) {
            unsigned x;
            if (fscanf(f, "%u", &x) != 1) return 2;
            tmpls[(size_t)k * T + j] = (uint16_t)x;
        }
    fclose(f);

    int target_k = atoi(argv[2]);
    uint64_t seed = strtoull(argv[3], NULL, 10);
    rng_s = seed * 0x9E3779B97F4A7C15ULL + 0xBF58476D1CE4E5B9ULL;
    if (!rng_s) rng_s = 1;
    double time_limit = atof(argv[4]);
    const char *out_path = argv[5];
    const char *init_path = (argc >= 7 && strcmp(argv[6], "-") != 0) ? argv[6] : NULL;
    double T0 = (argc >= 8) ? atof(argv[7]) : 2.0;
    double T1 = (argc >= 9) ? atof(argv[8]) : 0.08;

    hit_cnt = calloc(M, sizeof(uint8_t));
    uniq_v = calloc(M, sizeof(uint16_t));
    unhit_list = malloc(M * sizeof(int));
    unhit_pos = malloc(M * sizeof(int));
    memset(inD, 0, sizeof(inD));
    memset(gain, 0, sizeof(gain));
    for (int i = 0; i < MAXN; i++) D_pos[i] = -1;
    cur_k = 0;
    n_unhit = 0;
    for (long e = 0; e < M; e++) {
        unhit_add((int)e);
        int k = (int)(e / N), b = (int)(e % N);
        const uint16_t *tv = tmpls + (size_t)k * T;
        for (int j = 0; j < T; j++) {
            int u = b + (int)tv[j]; if (u >= N) u -= N;
            gain[u]++;
        }
    }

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
        while (n_unhit > 0) {
            int v = best_add_cand(-1);
            add_v(v);
        }
    }

    int best_k = 1000000;
    if (n_unhit == 0) {
        best_k = cur_k;
        save_del(out_path, D_list, cur_k);
        fprintf(stderr, "INIT VALID |D|=%d => n_keep=%d (R>=%d) %.2fs\n",
                best_k, N - best_k, N - best_k + 1, wall_sec() - t0);
    }

    int want_k = (target_k > 0) ? target_k : (cur_k - 1);
    while (cur_k > want_k) {
        int bu = D_list[0];
        for (int i = 1; i < cur_k; i++) if (gain[D_list[i]] < gain[bu]) bu = D_list[i];
        rem_v(bu);
    }

    int best_u = n_unhit;
    long steps = 0, acc = 0;
    double cycle = 25.0;
    double next_log = t0 + 10.0;
    double temp = T0;

    while (1) {
        if (n_unhit == 0) {
            if (cur_k < best_k) {
                best_k = cur_k;
                save_del(out_path, D_list, cur_k);
                fprintf(stderr, "  [SOLVED!] |D|=%d => n_keep=%d (R>=%d) step=%ld %.2fs\n",
                        best_k, N - best_k, N - best_k + 1, steps, wall_sec() - t0);
                fflush(stderr);
            }
            if (target_k > 0 && best_k <= target_k) break;
            int bu = D_list[0];
            for (int i = 1; i < cur_k; i++) if (gain[D_list[i]] < gain[bu]) bu = D_list[i];
            rem_v(bu);
            best_u = n_unhit;
            continue;
        }

        steps++;
        if ((steps & 511) == 0) {
            double now = wall_sec();
            double el = now - t0;
            if (el >= time_limit) break;
            double frac = fmod(el, cycle) / cycle;
            temp = T0 * pow(T1 / T0, frac);
            if (now >= next_log) {
                fprintf(stderr, "step=%ld (%.0f/s) acc=%.1f%% T=%.3f cur_k=%d best_k=%d(n=%d) unhit=%d best_u=%d %.1fs\n",
                        steps, steps / el, 100.0 * acc / steps, temp, cur_k, best_k, N - best_k, n_unhit, best_u, el);
                next_log = now + 10.0;
            }
        }

        int old_u = n_unhit;
        /* Pick u_out: 70% biased toward low loss (tournament of 4), 30% uniform */
        int u_out;
        if ((rnd() % 10) < 7) {
            u_out = D_list[rnd() % cur_k];
            for (int t = 0; t < 3; t++) {
                int c = D_list[rnd() % cur_k];
                if (gain[c] < gain[u_out]) u_out = c;
            }
        } else {
            u_out = D_list[rnd() % cur_k];
        }

        rem_v(u_out);

        /* Pick v_in:
         * 50%: best vertex inside a random unhit edge (focused repair)
         * 30%: random vertex inside a random unhit edge (exploration)
         * 20%: global best gain vertex (greedy) */
        int r = (int)(rnd() % 100);
        int v_in = -1;
        if (r < 50) {
            int e_rand = unhit_list[rnd() % n_unhit];
            int ek = e_rand / N, eb = e_rand % N;
            const uint16_t *tv = tmpls + (size_t)ek * T;
            int bg = -1, ties = 0;
            for (int j = 0; j < T; j++) {
                int v = eb + (int)tv[j]; if (v >= N) v -= N;
                if (inD[v] || v == u_out) continue;
                if (gain[v] > bg) { bg = gain[v]; v_in = v; ties = 1; }
                else if (gain[v] == bg) { ties++; if (rnd() % ties == 0) v_in = v; }
            }
        } else if (r < 80) {
            int e_rand = unhit_list[rnd() % n_unhit];
            int ek = e_rand / N, eb = e_rand % N;
            const uint16_t *tv = tmpls + (size_t)ek * T;
            int v = eb + (int)tv[rnd() % T]; if (v >= N) v -= N;
            if (!inD[v] && v != u_out) v_in = v;
        } else {
            v_in = best_add_cand(u_out);
        }

        if (v_in < 0) {
            add_v(u_out);
            continue;
        }

        int new_u = n_unhit - gain[v_in];
        int delta = new_u - old_u;
        if (delta <= 0 || rnd01() < exp(-(double)delta / temp)) {
            add_v(v_in);
            acc++;
            if (n_unhit < best_u) {
                best_u = n_unhit;
                if (best_u <= 2) {
                    fprintf(stderr, "  [CLOSE!] cur_k=%d unhit=%d step=%ld T=%.3f %.1fs\n",
                            cur_k, best_u, steps, temp, wall_sec() - t0);
                }
            }
        } else {
            add_v(u_out);
        }
    }

    fprintf(stderr, "DONE best_k=%d => n_keep=%d (R>=%d) best_u=%d steps=%ld %.2fs\n",
            best_k, N - best_k, N - best_k + 1, best_u, steps, wall_sec() - t0);
    return 0;
}
