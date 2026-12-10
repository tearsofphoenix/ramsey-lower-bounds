// tabu_ram.c — AlphaEvolve-style Two-Stage Global Tabu Search for (s,t,n) Ramsey repair (n <= 512)
// Compile: cc -O3 -Wall -o tabu_ram tabu_ram.c -lm

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define W 8
#define MAXN (64 * W)
typedef uint64_t u64;
typedef struct { u64 w[W]; } bs;

static int n, NW, S[2];
static bs G[2][MAXN];
static bs G_best[2][MAXN];
static int *cnt;
static int *badpos;
static int *badlist[2];
static int nbad[2];
static long cost_c[2];

static u64 rs = 88172645463325252ULL;
static inline u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double rnd01(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static inline void bs_clear(bs *a) { memset(a, 0, sizeof *a); }
static inline void bs_set(bs *a, int i) { a->w[i >> 6] |= 1ULL << (i & 63); }
static inline void bs_flip(bs *a, int i) { a->w[i >> 6] ^= 1ULL << (i & 63); }
static inline int bs_get(const bs *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline int bs_pop(const bs *a) {
    int c = 0;
    for (int k = 0; k < NW; k++) c += __builtin_popcountll(a->w[k]);
    return c;
}
static inline int bs_and_pop(const bs *a, const bs *b) {
    int c = 0;
    for (int k = 0; k < NW; k++) c += __builtin_popcountll(a->w[k] & b->w[k]);
    return c;
}
static inline void bs_and(bs *r, const bs *a, const bs *b) {
    for (int k = 0; k < NW; k++) r->w[k] = a->w[k] & b->w[k];
}
static inline int bs_empty(const bs *a) {
    u64 x = 0;
    for (int k = 0; k < NW; k++) x |= a->w[k];
    return x == 0;
}
static inline int bs_first(const bs *a) {
    for (int k = 0; k < NW; k++)
        if (a->w[k]) return (k << 6) + __builtin_ctzll(a->w[k]);
    return -1;
}
static inline int bs_next(const bs *a, int from) {
    int k = from >> 6;
    if (k >= NW) return -1;
    u64 m = a->w[k] & (~0ULL << (from & 63));
    for (;;) {
        if (m) return (k << 6) + __builtin_ctzll(m);
        if (++k >= NW) return -1;
        m = a->w[k];
    }
}
static inline void bs_above(bs *a, int i) {
    int k = i >> 6;
    for (int j = 0; j < k; j++) a->w[j] = 0;
    a->w[k] &= ((i & 63) == 63) ? 0ULL : (~0ULL << ((i & 63) + 1));
}
static inline int bs_and_above_pop(const bs *a, const bs *b, int i) {
    int k = i >> 6;
    int c = 0;
    u64 mask = ((i & 63) == 63) ? 0ULL : (~0ULL << ((i & 63) + 1));
    c += __builtin_popcountll(a->w[k] & b->w[k] & mask);
    for (int j = k + 1; j < NW; j++) c += __builtin_popcountll(a->w[j] & b->w[j]);
    return c;
}

static inline int E(int u, int v) { return u < v ? u * MAXN + v : v * MAXN + u; }
static inline int color(int u, int v) { return bs_get(&G[0][u], v) ? 0 : 1; }
static inline long total_cost(void) { return cost_c[0] + cost_c[1]; }

static void bad_remove(int c, int e) {
    int at = badpos[e];
    if (at < 0) return;
    int last = badlist[c][--nbad[c]];
    badlist[c][at] = last;
    badpos[last] = at;
    badpos[e] = -1;
}
static void bad_add(int c, int e) {
    if (badpos[e] >= 0) return;
    badpos[e] = nbad[c];
    badlist[c][nbad[c]++] = e;
}
static inline void bad_update(int c, int e) {
    if (cnt[e] > 0) bad_add(c, e);
    else bad_remove(c, e);
}

static inline int color_prune(int c, const bs *P, int need) {
    bs rem = *P;
    int colors = 0;
    while (!bs_empty(&rem)) {
        colors++;
        if (colors >= need) return 0;
        bs avail = rem;
        while (!bs_empty(&avail)) {
            int v = bs_first(&avail);
            rem.w[v >> 6] &= ~(1ULL << (v & 63));
            avail.w[v >> 6] &= ~(1ULL << (v & 63));
            for (int i = 0; i < NW; i++) avail.w[i] &= ~G[c][v].w[i];
        }
    }
    return 1;
}

static void count_k_bound(int c, const bs *P, int k, long limit, long *tot) {
    if (*tot > limit) return;
    if (k == 0) { (*tot)++; return; }
    int rem = bs_pop(P);
    if (rem < k) return;
    if (k == 1) { *tot += rem; return; }
    if (k == 2) {
        for (int v = bs_next(P, 0); v >= 0 && rem >= 2; v = bs_next(P, v + 1), rem--) {
            *tot += bs_and_above_pop(P, &G[c][v], v);
            if (*tot > limit) return;
        }
        return;
    }
    if (k >= 5 && rem >= k + 2 && color_prune(c, P, k)) return;
    for (int v = bs_next(P, 0); v >= 0 && rem >= k; v = bs_next(P, v + 1), rem--) {
        bs Q;
        bs_and(&Q, P, &G[c][v]);
        bs_above(&Q, v);
        if (k == 3) {
            int qr = bs_pop(&Q);
            if (qr < 2) continue;
            for (int u = bs_next(&Q, 0); u >= 0 && qr >= 2; u = bs_next(&Q, u + 1), qr--) {
                *tot += bs_and_above_pop(&Q, &G[c][u], u);
                if (*tot > limit) return;
            }
        } else {
            if (bs_pop(&Q) >= k - 1) {
                count_k_bound(c, &Q, k - 1, limit, tot);
                if (*tot > limit) return;
            }
        }
    }
}

static long count_k(int c, const bs *P, int k) {
    long tot = 0;
    count_k_bound(c, P, k, 1L << 60, &tot);
    return tot;
}

static int stk[64];
typedef void (*cb_t)(int *vs, int k, void *ctx);
static void enum_k(int c, const bs *P, int k, int depth, cb_t fn, void *ctx) {
    if (k == 0) { fn(stk, depth, ctx); return; }
    int rem = bs_pop(P);
    if (rem < k) return;
    if (k >= 5 && rem >= k + 2 && color_prune(c, P, k)) return;
    for (int v = bs_next(P, 0); v >= 0 && rem >= k; v = bs_next(P, v + 1), rem--) {
        bs Q;
        bs_and(&Q, P, &G[c][v]);
        bs_above(&Q, v);
        if (k > 1 && bs_pop(&Q) < k - 1) continue;
        stk[depth] = v;
        enum_k(c, &Q, k - 1, depth + 1, fn, ctx);
    }
}

typedef struct { int u, v, c, delta; long ncliques; } upd_ctx;
static void apply_cb(int *vs, int k, void *vctx) {
    upd_ctx *x = (upd_ctx *)vctx;
    int a[64];
    int m = 0;
    a[m++] = x->u;
    a[m++] = x->v;
    for (int i = 0; i < k; i++) a[m++] = vs[i];
    x->ncliques++;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if (i == 0 && j == 1) continue;
            int e = E(a[i], a[j]);
            cnt[e] += x->delta;
            bad_update(x->c, e);
        }
    }
}

static void flip(int u, int v) {
    int c = color(u, v), c2 = 1 - c, e = E(u, v);
    bs P;
    bs_and(&P, &G[c][u], &G[c][v]);
    long destroyed = cnt[e];
    if (destroyed > 0) {
        upd_ctx x = {u, v, c, -1, 0};
        enum_k(c, &P, S[c] - 2, 0, apply_cb, &x);
    }
    bad_remove(c, e);
    cnt[e] = 0;
    bs_flip(&G[0][u], v); bs_flip(&G[0][v], u);
    bs_flip(&G[1][u], v); bs_flip(&G[1][v], u);
    bs_and(&P, &G[c2][u], &G[c2][v]);
    upd_ctx x2 = {u, v, c2, +1, 0};
    enum_k(c2, &P, S[c2] - 2, 0, apply_cb, &x2);
    long created = x2.ncliques;
    cnt[e] = (int)created;
    bad_update(c2, e);
    cost_c[c] -= destroyed;
    cost_c[c2] += created;
}

static inline long would_create_bound(int u, int v, long limit) {
    int c2 = 1 - color(u, v);
    bs P;
    bs_and(&P, &G[c2][u], &G[c2][v]);
    long tot = 0;
    count_k_bound(c2, &P, S[c2] - 2, limit, &tot);
    return tot;
}

static void make_blue(void) {
    for (int u = 0; u < n; u++) {
        bs_clear(&G[1][u]);
        for (int v = 0; v < n; v++)
            if (u != v && !bs_get(&G[0][u], v)) bs_set(&G[1][u], v);
    }
}

static void init_cb(int *vs, int k, void *vctx) {
    int c = *(int *)vctx;
    cost_c[c]++;
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            cnt[E(vs[i], vs[j])]++;
}

static void init_counts(void) {
    memset(cnt, 0, (size_t)MAXN * MAXN * sizeof(int));
    memset(badpos, -1, (size_t)MAXN * MAXN * sizeof(int));
    nbad[0] = nbad[1] = 0;
    cost_c[0] = cost_c[1] = 0;
    bs all; bs_clear(&all);
    for (int i = 0; i < n; i++) bs_set(&all, i);
    for (int c = 0; c < 2; c++) {
        int cc = c;
        enum_k(c, &all, S[c], 0, init_cb, &cc);
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (color(u, v) == c && cnt[E(u, v)] > 0) bad_add(c, E(u, v));
    }
}

static void exact(long *r, long *b) {
    bs all; bs_clear(&all);
    for (int i = 0; i < n; i++) bs_set(&all, i);
    *r = count_k(0, &all, S[0]);
    *b = count_k(1, &all, S[1]);
}

static void read_g6(const char *s) {
    const unsigned char *p = (const unsigned char *)s;
    if (*p == '>') p += 10;
    if (*p == 126) { n = ((p[1] - 63) << 12) | ((p[2] - 63) << 6) | (p[3] - 63); p += 4; }
    else { n = *p++ - 63; }
    if (n > MAXN) { fprintf(stderr, "n=%d > MAXN\n", n); exit(1); }
    NW = (n + 63) >> 6;
    for (int i = 0; i < n; i++) { bs_clear(&G[0][i]); bs_clear(&G[1][i]); }
    int bit = 0, byte = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (!bit) { byte = *p++ - 63; bit = 6; }
            if ((byte >> --bit) & 1) { bs_set(&G[0][i], j); bs_set(&G[0][j], i); }
        }
    }
}

static void write_g6(FILE *f) {
    if (n <= 62) fputc(n + 63, f);
    else { fputc(126, f); fputc(((n >> 12) & 63) + 63, f); fputc(((n >> 6) & 63) + 63, f); fputc((n & 63) + 63, f); }
    int byte = 0, bit = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            byte = (byte << 1) | bs_get(&G[0][i], j);
            if (++bit == 6) { fputc(byte + 63, f); byte = 0; bit = 0; }
        }
    }
    if (bit) fputc((byte << (6 - bit)) + 63, f);
    fputc('\n', f);
}

static void save_g6_atomic(const char *path) {
    char tmp[1024];
    snprintf(tmp, sizeof tmp, "%s.tmp.%ld", path, (long)rand());
    FILE *f = fopen(tmp, "w");
    if (!f) return;
    write_g6(f);
    fclose(f);
    rename(tmp, path);
}

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

typedef struct { int e; double hscore; } Cand;

static void add_vertex_init(const char *mode, double perturb_p, double *avg_rdeg_out) {
    int old_n = n;
    double sum_r = 0;
    for (int v = 0; v < old_n; v++) sum_r += bs_pop(&G[0][v]);
    double avg_r = sum_r / old_n;
    *avg_rdeg_out = avg_r;

    int nv = old_n;
    n = old_n + 1;
    NW = (n + 63) >> 6;
    bs_clear(&G[0][nv]);
    bs_clear(&G[1][nv]);

    if (!strcmp(mode, "random_deg")) {
        double p_red = avg_r / (double)(old_n - 1);
        for (int u = 0; u < old_n; u++) {
            int c = (rnd01() < p_red) ? 0 : 1;
            bs_set(&G[c][nv], u);
            bs_set(&G[c][u], nv);
        }
        fprintf(stderr, "init=random_deg p_red=%.3f\n", p_red);
        return;
    }

    // Clone low-conflict vertex + optional perturbation
    long best_k = 1L << 60;
    int cand_v[MAXN], nc = 0;
    long vals[MAXN];
    for (int v = 0; v < old_n; v++) {
        long kr = count_k(0, &G[0][v], S[0] - 2);
        cand_v[nc] = v; vals[nc] = kr; nc++;
        if (kr < best_k) best_k = kr;
    }
    int top[MAXN], nt = 0;
    long cap = best_k + best_k / 6 + 3;
    for (int i = 0; i < nc; i++) if (vals[i] <= cap) top[nt++] = cand_v[i];
    int v = top[rnd() % nt];

    for (int u = 0; u < old_n; u++) {
        if (u == v) continue;
        int c = bs_get(&G[0][v], u) ? 0 : 1;
        if (perturb_p > 0.0 && rnd01() < perturb_p) c = 1 - c;
        bs_set(&G[c][nv], u);
        bs_set(&G[c][u], nv);
    }
    int twin_c = (!strcmp(mode, "clone_blue")) ? 1 : 0;
    bs_set(&G[twin_c][nv], v);
    bs_set(&G[twin_c][v], nv);
    fprintf(stderr, "init=%s cloned v=%d twin_c=%d perturb=%.2f (est_r=%ld pool=%d)\n",
        mode, v, twin_c, perturb_p, vals[v], nt);
}

static void save_best_state(void) {
    memcpy(G_best[0], G[0], (size_t)n * sizeof(bs));
    memcpy(G_best[1], G[1], (size_t)n * sizeof(bs));
}
static void load_best_state(void) {
    memcpy(G[0], G_best[0], (size_t)n * sizeof(bs));
    memcpy(G[1], G_best[1], (size_t)n * sizeof(bs));
    init_counts();
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s s t seed time_sec start.g6 [--init clone_red|clone_perturb|random_deg] [--perturb 0.08] [--cand 48] [--stall 600] [--out sol.g6] [--best best.g6] [--noadd]\n", argv[0]);
        return 1;
    }
    S[0] = atoi(argv[1]);
    S[1] = atoi(argv[2]);
    uint64_t seed = strtoull(argv[3], NULL, 10);
    rs = seed * 0x9E3779B97F4A7C15ULL + 0xBF58476D1CE4E5B9ULL;
    if (rs == 0) rs = 1;
    double time_limit = atof(argv[4]);
    const char *start_path = argv[5];

    const char *init_mode = "clone_perturb";
    double perturb_p = 0.08;
    int cand_k = 48;
    long stall_kick = 600;
    int no_add = 0;
    const char *out_path = NULL;
    const char *best_path = NULL;

    for (int i = 6; i < argc; i++) {
        if (!strcmp(argv[i], "--init") && i + 1 < argc) init_mode = argv[++i];
        else if (!strcmp(argv[i], "--perturb") && i + 1 < argc) perturb_p = atof(argv[++i]);
        else if (!strcmp(argv[i], "--cand") && i + 1 < argc) cand_k = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--stall") && i + 1 < argc) stall_kick = atol(argv[++i]);
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) out_path = argv[++i];
        else if (!strcmp(argv[i], "--best") && i + 1 < argc) best_path = argv[++i];
        else if (!strcmp(argv[i], "--noadd")) no_add = 1;
    }

    cnt = calloc((size_t)MAXN * MAXN, sizeof(int));
    badpos = malloc((size_t)MAXN * MAXN * sizeof(int));
    badlist[0] = malloc((size_t)MAXN * MAXN * sizeof(int));
    badlist[1] = malloc((size_t)MAXN * MAXN * sizeof(int));
    long *tabu = calloc((size_t)MAXN * MAXN, sizeof(long));

    FILE *f = fopen(start_path, "r");
    static char line[1 << 18];
    if (!f || !fgets(line, sizeof line, f)) { perror("open start"); return 1; }
    fclose(f);
    line[strcspn(line, "\r\n")] = 0;
    read_g6(line);
    make_blue();

    double avg_rdeg = 0.0;
    if (!no_add) {
        if (!strcmp(init_mode, "clone_red")) perturb_p = 0.0;
        add_vertex_init(init_mode, perturb_p, &avg_rdeg);
    } else {
        for (int v = 0; v < n; v++) avg_rdeg += bs_pop(&G[0][v]);
        avg_rdeg /= n;
    }

    double t0 = wall_sec();
    init_counts();
    fprintf(stderr, "n=%d start: R=%ld B=%ld total=%ld bad_e=(%d,%d)\n",
        n, cost_c[0], cost_c[1], total_cost(), nbad[0], nbad[1]);

    // Greedy descent on new vertex's incident edges first
    if (!no_add) {
        int nv = n - 1;
        for (int pass = 0; pass < 4; pass++) {
            int moved = 0;
            int perm[MAXN];
            for (int u = 0; u < nv; u++) perm[u] = u;
            for (int i = nv - 1; i > 0; i--) {
                int j = (int)(rnd() % (i + 1));
                int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
            }
            for (int idx = 0; idx < nv; idx++) {
                int u = perm[idx], e = E(u, nv);
                long de = cnt[e];
                if (de == 0) continue;
                long cr = would_create_bound(u, nv, de - 1);
                if (cr < de) { flip(u, nv); moved = 1; }
            }
            if (!moved) break;
        }
        fprintf(stderr, "after nv-descent: R=%ld B=%ld total=%ld bad_e=(%d,%d)\n",
            cost_c[0], cost_c[1], total_cost(), nbad[0], nbad[1]);
    }

    long best = total_cost();
    save_best_state();
    if (best_path && best > 0) save_g6_atomic(best_path);

    // Estimate average common-neighbor counts for heuristic scaling
    double r_frac = avg_rdeg / (double)(n - 1);
    double b_frac = 1.0 - r_frac;
    double exp_cn[2] = { r_frac * r_frac * n, b_frac * b_frac * n };

    double w0 = 1.0;
    long step = 0, stall = 0, kicks = 0;
    double next_log = t0 + 10.0;

    Cand top_c[2][128];

    while (total_cost() > 0) {
        step++;
        if ((step & 63) == 0 && (wall_sec() - t0) >= time_limit) break;

        // Smooth adaptive color-balance weight w0
        if ((step & 31) == 0) {
            if (cost_c[0] > 0 && cost_c[1] == 0) {
                w0 *= 1.04; if (w0 > 25.0) w0 = 25.0;
            } else if (cost_c[1] > 0 && cost_c[0] == 0) {
                w0 *= 0.96; if (w0 < 0.08) w0 = 0.08;
            } else if (cost_c[0] > 3 * cost_c[1]) {
                w0 *= 1.02; if (w0 > 15.0) w0 = 15.0;
            } else if (cost_c[1] > 3 * cost_c[0]) {
                w0 *= 0.98; if (w0 < 0.15) w0 = 0.15;
            }
        }

        // Strategic Kick + periodic best-state rewind
        if (stall >= stall_kick) {
            kicks++;
            if (kicks % 3 == 0 && total_cost() > best + 25) {
                load_best_state();
                memset(tabu, 0, (size_t)MAXN * MAXN * sizeof(long));
            }
            int k_flips = 3 + (int)(rnd() % 6);
            for (int k = 0; k < k_flips; k++) {
                int c = (nbad[0] == 0) ? 1 : ((nbad[1] == 0) ? 0 : (int)(rnd() & 1));
                if (nbad[c] == 0) break;
                int e = badlist[c][rnd() % nbad[c]];
                int u = e / MAXN, v = e % MAXN;
                flip(u, v);
                tabu[e] = step + 20 + (long)(rnd() % 20);
            }
            // Gently randomize w0 around 1.0
            w0 = exp((rnd01() * 1.4) - 0.5);
            stall = 0;
            if (total_cost() < best) {
                best = total_cost();
                save_best_state();
                if (best_path && best > 0) save_g6_atomic(best_path);
            }
            continue;
        }

        // STAGE 1: Scan active violating edges -> select top candidates per color
        int half_k = cand_k / 2;
        if (half_k > 64) half_k = 64;
        int ntop[2] = {0, 0};

        for (int c = 0; c < 2; c++) {
            int nb = nbad[c];
            if (nb == 0) continue;
            int c2 = 1 - c;
            int scan = (nb <= 600) ? nb : 600;
            int off = (nb <= 600) ? 0 : (int)(rnd() % nb);
            int k_lim = (nbad[1 - c] == 0) ? cand_k : half_k;
            if (k_lim > 96) k_lim = 96;

            for (int i = 0; i < scan; i++) {
                int idx = off + i;
                if (idx >= nb) idx -= nb;
                int e = badlist[c][idx];
                int u = e / MAXN, v = e % MAXN;
                int de = cnt[e];
                int is_tabu = (tabu[e] >= step);
                // If tabu, only consider if de is large enough that aspiration is plausible
                if (is_tabu && total_cost() - de >= best) continue;

                int cn = bs_and_pop(&G[c2][u], &G[c2][v]);
                // Heuristic: higher destroyed cliques, lower opposite common-neighbors
                double hs = (double)de - 0.12 * ((double)cn - exp_cn[c2]) + 0.05 * rnd01();
                if (is_tabu) hs -= 0.5;

                int nt = ntop[c];
                if (nt < k_lim) {
                    top_c[c][nt].e = e;
                    top_c[c][nt].hscore = hs;
                    ntop[c]++;
                } else {
                    // Replace minimum if better
                    int min_i = 0;
                    double min_v = top_c[c][0].hscore;
                    for (int j = 1; j < nt; j++) {
                        if (top_c[c][j].hscore < min_v) { min_v = top_c[c][j].hscore; min_i = j; }
                    }
                    if (hs > min_v) {
                        top_c[c][min_i].e = e;
                        top_c[c][min_i].hscore = hs;
                    }
                }
            }
        }

        // Sort Stage-1 survivors descending by hscore so Stage-2 sets tight lim immediately!
        for (int c = 0; c < 2; c++) {
            int nt = ntop[c];
            for (int i = 1; i < nt; i++) {
                Cand key = top_c[c][i];
                int j = i - 1;
                while (j >= 0 && top_c[c][j].hscore < key.hscore) {
                    top_c[c][j + 1] = top_c[c][j];
                    j--;
                }
                top_c[c][j + 1] = key;
            }
        }

        // STAGE 2: Exact bounded delta evaluation on all Stage-1 survivors
        int bu = -1, bv = -1;
        double bdw = 1e30;
        int ties = 0;
        long cur_tot = total_cost();

        for (int c = 0; c < 2; c++) {
            for (int i = 0; i < ntop[c]; i++) {
                int e = top_c[c][i].e;
                int u = e / MAXN, v = e % MAXN;
                long de = cnt[e];
                long lim = 1L << 50;
                if (bu >= 0) {
                    double lim_d = (c == 0) ? (bdw + w0 * (double)de) : ((bdw + (double)de) / w0);
                    lim = (lim_d < 0.0) ? -1L : (long)floor(lim_d + 1e-6);
                }
                if (tabu[e] >= step) {
                    long asp = best - 1 - cur_tot + de;
                    if (asp < lim) lim = asp;
                }
                if (lim < 0) continue;
                long cr = would_create_bound(u, v, lim);
                if (cr > lim) continue;
                long net = cr - de;
                if (tabu[e] >= step && cur_tot + net >= best) continue;

                double dw = (c == 0) ? ((double)cr - w0 * (double)de) : (w0 * (double)cr - (double)de);
                if (dw < bdw - 1e-9) {
                    bdw = dw; bu = u; bv = v; ties = 1;
                } else if (fabs(dw - bdw) <= 1e-9 && rnd() % (++ties) == 0) {
                    bu = u; bv = v;
                }
            }
        }

        if (bu < 0) {
            // Fallback: pick any non-tabu bad edge
            int c = (nbad[0] > 0) ? 0 : 1;
            int e = badlist[c][rnd() % nbad[c]];
            bu = e / MAXN; bv = e % MAXN;
        }

        flip(bu, bv);
        int ten_base = (cur_tot <= 20) ? 6 : 14;
        int ten_span = (cur_tot <= 20) ? 10 : 20;
        tabu[E(bu, bv)] = step + ten_base + (long)(rnd() % ten_span);

        if (total_cost() < best) {
            best = total_cost();
            stall = 0;
            save_best_state();
            if (best_path && best > 0) save_g6_atomic(best_path);
            if (best <= 40 || best % 10 == 0) {
                fprintf(stderr, "  [NEW BEST] step=%ld total=%ld (R=%ld B=%ld) bad_e=(%d,%d) w0=%.2f %.1fs\n",
                    step, best, cost_c[0], cost_c[1], nbad[0], nbad[1], w0, wall_sec() - t0);
            }
        } else {
            stall++;
        }

        if ((step & 127) == 0) {
            double now = wall_sec();
            if (now >= next_log) {
                fprintf(stderr, "step=%ld (%.0f/s) cur=%ld(R=%ld,B=%ld) best=%ld w0=%.2f kicks=%ld %.1fs\n",
                    step, step / (now - t0 + 1e-9), total_cost(), cost_c[0], cost_c[1], best, w0, kicks, now - t0);
                next_log = now + 15.0;
            }
        }
    }

    long r, b;
    exact(&r, &b);
    double elapsed = wall_sec() - t0;
    fprintf(stderr, "DONE step=%ld (%.0f/s) tracked=(%ld,%ld) exact=(%ld,%ld) best=%ld time=%.2fs\n",
        step, step / (elapsed + 1e-9), cost_c[0], cost_c[1], r, b, best, elapsed);
    if (r != cost_c[0] || b != cost_c[1]) {
        fprintf(stderr, "BUG: tracked mismatch!\n");
        return 2;
    }
    if (r == 0 && b == 0) {
        fprintf(stderr, "!!! SOLVED R(%d,%d) >= %d (n=%d) !!!\n", S[0], S[1], n + 1, n);
        if (out_path) save_g6_atomic(out_path);
        write_g6(stdout);
    }
    return 0;
}
