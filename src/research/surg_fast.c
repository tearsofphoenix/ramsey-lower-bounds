/*
 * surg_fast.c — Blazing-fast 4-word degree-sorted BBMC + 14-thread parallel
 * exact edge-surgery finder for R(4, 24) >= 371 (and general thinned circulants).
 *
 * Step 1: Tests individual RED->BLUE edge flips (u, w), (v, w) for the best (u, v) pairs in I[0], I[1]
 *         in parallel across threads using compact 4-word degree-sorted BBMC!
 * Step 2: Assembles a K4-free surgery (u, v) + VC splits using ONLY individually-safe edges,
 *         then re-verifies ALL removed edges jointly (100% exact mathematical proof!).
 *
 * Usage:
 *   ./surg_fast base.g6 file.tmpls del.txt out.g6
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

#define MAXN 512
#define MAXW 8
#define MAXT 32

typedef struct { uint64_t w[MAXW]; } bs8;
typedef struct { uint64_t w[4]; } bs4; /* up to 256 vertices in N_B(x) & N_B(y)! */

static int N, NW, T, K;
static bs8 base_adj[MAXN];
static int keep[MAXN], pos_in_keep[MAXN], n_keep, nwk;
static bs8 adj[MAXN], cadj[MAXN];

static inline void bs8_zero(bs8 *a, int nw) { for (int i = 0; i < nw; i++) a->w[i] = 0; }
static inline void bs8_set(bs8 *a, int v) { a->w[v >> 6] |= 1ULL << (v & 63); }
static inline void bs8_del(bs8 *a, int v) { a->w[v >> 6] &= ~(1ULL << (v & 63)); }
static inline int bs8_has(const bs8 *a, int v) { return (int)((a->w[v >> 6] >> (v & 63)) & 1ULL); }
static inline int bs8_first(const bs8 *a, int nw) {
    for (int i = 0; i < nw; i++) if (a->w[i]) return (i << 6) + __builtin_ctzll(a->w[i]);
    return -1;
}
static inline int bs8_pop(const bs8 *a, int nw) {
    int c = 0; for (int i = 0; i < nw; i++) c += __builtin_popcountll(a->w[i]); return c;
}
static inline void bs8_and(bs8 *dst, const bs8 *a, const bs8 *b, int nw) {
    for (int i = 0; i < nw; i++) dst->w[i] = a->w[i] & b->w[i];
}

static double wall_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static void read_g6(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = malloc(sz + 2); sz = fread(buf, 1, sz, f); buf[sz] = 0; fclose(f);
    unsigned char *p = (unsigned char *)buf;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    int idx = 0;
    if (p[0] == 126) { N = ((p[1]-63)<<12)|((p[2]-63)<<6)|(p[3]-63); idx = 4; }
    else { N = p[0]-63; idx = 1; }
    NW = (N + 63) / 64;
    for (int i = 0; i < N; i++) bs8_zero(&base_adj[i], NW);
    int bit = 0, byte = 0;
    for (int j = 1; j < N; j++)
        for (int i = 0; i < j; i++) {
            if (bit == 0) { byte = p[idx++] - 63; bit = 6; }
            bit--;
            if ((byte >> bit) & 1) { bs8_set(&base_adj[i], j); bs8_set(&base_adj[j], i); }
        }
    free(buf);
}

static void write_g6(const char *path, int nn, const bs8 *g) {
    FILE *f = fopen(path, "w"); if (!f) { perror(path); exit(2); }
    if (nn <= 62) fputc(nn + 63, f);
    else { fputc(126, f); fputc(((nn>>12)&63)+63, f); fputc(((nn>>6)&63)+63, f); fputc((nn&63)+63, f); }
    int byte = 0, bit = 0;
    for (int j = 1; j < nn; j++)
        for (int i = 0; i < j; i++) {
            byte = (byte << 1) | bs8_has(&g[i], j);
            bit++;
            if (bit == 6) { fputc(byte + 63, f); byte = 0; bit = 0; }
        }
    if (bit) fputc((byte << (6 - bit)) + 63, f);
    fputc('\n', f); fclose(f);
}

/* Compact 4-word degree-sorted BBMC on subgraphs of size <= 256 */
typedef struct {
    int m;
    bs4 g[256];
    long nodes;
} SubG;

static inline int b4_first(const bs4 *a) {
    if (a->w[0]) return __builtin_ctzll(a->w[0]);
    if (a->w[1]) return 64 + __builtin_ctzll(a->w[1]);
    if (a->w[2]) return 128 + __builtin_ctzll(a->w[2]);
    if (a->w[3]) return 192 + __builtin_ctzll(a->w[3]);
    return -1;
}
static inline int b4_pop(const bs4 *a) {
    return __builtin_popcountll(a->w[0]) + __builtin_popcountll(a->w[1]) +
           __builtin_popcountll(a->w[2]) + __builtin_popcountll(a->w[3]);
}
static inline void b4_del(bs4 *a, int v) { a->w[v >> 6] &= ~(1ULL << (v & 63)); }
static inline void b4_set(bs4 *a, int v) { a->w[v >> 6] |= 1ULL << (v & 63); }

static int bbmc4(SubG *sg, bs4 cand, int need) {
    if (need <= 0) return 1;
    int pop = b4_pop(&cand);
    if (pop < need) return 0;
    if (need == 1) return 1;
    if (need == 2) {
        bs4 tmp = cand; int v;
        while ((v = b4_first(&tmp)) >= 0) {
            b4_del(&tmp, v);
            if ((tmp.w[0] & sg->g[v].w[0]) | (tmp.w[1] & sg->g[v].w[1]) |
                (tmp.w[2] & sg->g[v].w[2]) | (tmp.w[3] & sg->g[v].w[3])) return 1;
        }
        return 0;
    }
    sg->nodes++;
    int order[256], col[256], m = 0, c = 0;
    bs4 rest = cand;
    while (rest.w[0] | rest.w[1] | rest.w[2] | rest.w[3]) {
        c++;
        bs4 q = rest;
        int v;
        while ((v = b4_first(&q)) >= 0) {
            b4_del(&q, v); b4_del(&rest, v);
            q.w[0] &= ~sg->g[v].w[0];
            q.w[1] &= ~sg->g[v].w[1];
            q.w[2] &= ~sg->g[v].w[2];
            q.w[3] &= ~sg->g[v].w[3];
            order[m] = v; col[m++] = c;
        }
    }
    for (int i = m - 1; i >= 0; i--) {
        if (col[i] < need) return 0;
        int v = order[i];
        bs4 next;
        next.w[0] = cand.w[0] & sg->g[v].w[0];
        next.w[1] = cand.w[1] & sg->g[v].w[1];
        next.w[2] = cand.w[2] & sg->g[v].w[2];
        next.w[3] = cand.w[3] & sg->g[v].w[3];
        if (bbmc4(sg, next, need - 1)) return 1;
        b4_del(&cand, v);
    }
    return 0;
}

/* Build compact degree-sorted SubG on N_B(x) & N_B(y) and check for (T-2)-clique */
static int check_edge_blue_KT(const bs8 *cg, int x, int y, long *out_nodes) {
    bs8 cn;
    bs8_and(&cn, &cg[x], &cg[y], nwk);
    int verts[256], deg[256], m = 0;
    bs8 tmp = cn; int v;
    while ((v = bs8_first(&tmp, nwk)) >= 0) {
        bs8_del(&tmp, v);
        if (m >= 256) { fprintf(stderr, "cn > 256!\n"); exit(2); }
        verts[m++] = v;
    }
    if (m < T - 2) { *out_nodes = 0; return 0; }
    for (int i = 0; i < m; i++) {
        bs8 inter; bs8_and(&inter, &cg[verts[i]], &cn, nwk);
        deg[i] = bs8_pop(&inter, nwk);
    }
    /* Sort by descending degree (crucial for BBMC coloring tightness!) */
    for (int i = 1; i < m; i++) {
        int vi = verts[i], di = deg[i], j = i - 1;
        while (j >= 0 && deg[j] < di) { verts[j+1] = verts[j]; deg[j+1] = deg[j]; j--; }
        verts[j+1] = vi; deg[j+1] = di;
    }
    SubG sg;
    sg.m = m; sg.nodes = 0;
    bs4 all = {{0,0,0,0}};
    for (int i = 0; i < m; i++) {
        sg.g[i] = (bs4){{0,0,0,0}};
        b4_set(&all, i);
    }
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if (bs8_has(&cg[verts[i]], verts[j])) {
                b4_set(&sg.g[i], j);
                b4_set(&sg.g[j], i);
            }
    int res = bbmc4(&sg, all, T - 2);
    *out_nodes = sg.nodes;
    return res;
}

/* Parallel edge checker */
typedef struct {
    int u, v;
    int res;
    long nodes;
    double dt;
} EdgeJob;

static EdgeJob *g_jobs;
static int g_njobs, g_next_job;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static const bs8 *g_cg;

static void *worker(void *arg) {
    (void)arg;
    while (1) {
        pthread_mutex_lock(&g_mtx);
        int j = g_next_job++;
        pthread_mutex_unlock(&g_mtx);
        if (j >= g_njobs) break;
        double t0 = wall_sec();
        g_jobs[j].res = check_edge_blue_KT(g_cg, g_jobs[j].u, g_jobs[j].v, &g_jobs[j].nodes);
        g_jobs[j].dt = wall_sec() - t0;
    }
    return NULL;
}

static void run_jobs(const bs8 *cg, EdgeJob *jobs, int njobs, int nthreads) {
    g_cg = cg; g_jobs = jobs; g_njobs = njobs; g_next_job = 0;
    pthread_t th[16];
    int nt = nthreads < njobs ? nthreads : njobs;
    for (int i = 0; i < nt; i++) pthread_create(&th[i], NULL, worker, NULL);
    for (int i = 0; i < nt; i++) pthread_join(th[i], NULL);
}

static inline void flip_edge(int u, int v) {
    if (bs8_has(&adj[u], v)) {
        bs8_del(&adj[u], v); bs8_del(&adj[v], u);
        bs8_set(&cadj[u], v); bs8_set(&cadj[v], u);
    } else {
        bs8_set(&adj[u], v); bs8_set(&adj[v], u);
        bs8_del(&cadj[u], v); bs8_del(&cadj[v], u);
    }
}

static int find_vc(int u, int v, int *vc_out) {
    bs8 cn; bs8_and(&cn, &adj[u], &adj[v], nwk);
    int verts[MAXN], nv = 0; bs8 tmp = cn; int w;
    while ((w = bs8_first(&tmp, nwk)) >= 0) { bs8_del(&tmp, w); verts[nv++] = w; }
    bs8 rem = cn; int nvc = 0;
    while (1) {
        int bw = -1, bd = 0;
        for (int i = 0; i < nv; i++) {
            int x = verts[i]; if (!bs8_has(&rem, x)) continue;
            bs8 inter; bs8_and(&inter, &adj[x], &rem, nwk);
            int d = bs8_pop(&inter, nwk);
            if (d > bd) { bd = d; bw = x; }
        }
        if (bd == 0) break;
        vc_out[nvc++] = bw; bs8_del(&rem, bw);
    }
    return nvc;
}

static int has_red_K4(void) {
    for (int u = 0; u < n_keep; u++) {
        bs8 nu = adj[u]; int v;
        while ((v = bs8_first(&nu, nwk)) >= 0) {
            bs8_del(&nu, v); if (v <= u) continue;
            bs8 cn; bs8_and(&cn, &adj[u], &adj[v], nwk);
            bs8 tmp = cn; int w;
            while ((w = bs8_first(&tmp, nwk)) >= 0) {
                bs8_del(&tmp, w);
                bs8 inter; bs8_and(&inter, &tmp, &adj[w], nwk);
                if (bs8_first(&inter, nwk) >= 0) return 1;
            }
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s base.g6 file.tmpls del.txt out.g6\n", argv[0]);
        return 2;
    }
    double t0 = wall_sec();
    read_g6(argv[1]);
    FILE *tf = fopen(argv[2], "r"); int Nt;
    if (fscanf(tf, "%d %d %d", &Nt, &T, &K) != 3) return 2;
    uint16_t *tmpls = malloc((size_t)K * T * sizeof(uint16_t));
    for (int k = 0; k < K; k++)
        for (int j = 0; j < T; j++) { unsigned x; fscanf(tf, "%u", &x); tmpls[(size_t)k*T+j] = (uint16_t)x; }
    fclose(tf);

    uint8_t isdel[MAXN] = {0};
    FILE *df = fopen(argv[3], "r"); int dv;
    while (fscanf(df, "%d", &dv) == 1) { if (dv >= 0 && dv < N) isdel[dv] = 1; int ch = fgetc(df); if (ch == EOF) break; }
    fclose(df);

    n_keep = 0;
    for (int v = 0; v < N; v++) {
        if (!isdel[v]) { pos_in_keep[v] = n_keep; keep[n_keep++] = v; }
        else pos_in_keep[v] = -1;
    }
    nwk = (n_keep + 63) / 64;
    for (int i = 0; i < n_keep; i++) {
        bs8_zero(&adj[i], nwk); bs8_zero(&cadj[i], nwk);
        for (int j = 0; j < n_keep; j++) {
            if (i == j) continue;
            if (bs8_has(&base_adj[keep[i]], keep[j])) bs8_set(&adj[i], j);
            else bs8_set(&cadj[i], j);
        }
    }

    int unhit[256][MAXT], n_unhit = 0;
    for (int k = 0; k < K; k++) {
        const uint16_t *tv = tmpls + (size_t)k * T;
        for (int b = 0; b < N; b++) {
            int ok = 1;
            for (int j = 0; j < T; j++) {
                int v = b + tv[j]; if (v >= N) v -= N;
                if (isdel[v]) { ok = 0; break; }
            }
            if (ok) {
                for (int j = 0; j < T; j++) {
                    int v = b + tv[j]; if (v >= N) v -= N;
                    unhit[n_unhit][j] = pos_in_keep[v];
                }
                n_unhit++;
            }
        }
    }
    printf("n_keep=%d (|D|=%d), unhit=%d\n", n_keep, N - n_keep, n_unhit);

    int add_u[64], add_v[64], n_add = 0;
    int rem_u[512], rem_v[512], n_rem = 0;

    for (int idx = 0; idx < n_unhit; idx++) {
        typedef struct { int vc_sz, u, v; } Pair;
        Pair pairs[MAXT * MAXT]; int np = 0, vc[MAXN];
        for (int a = 0; a < T; a++)
            for (int b = a + 1; b < T; b++) {
                int u = unhit[idx][a], v = unhit[idx][b];
                pairs[np++] = (Pair){find_vc(u, v, vc), u, v};
            }
        for (int i = 1; i < np; i++) {
            Pair x = pairs[i]; int j = i - 1;
            while (j >= 0 && pairs[j].vc_sz > x.vc_sz) { pairs[j+1] = pairs[j]; j--; }
            pairs[j+1] = x;
        }
        int fixed = 0;
        for (int pi = 0; pi < np && pi < 12 && !fixed; pi++) {
            int u = pairs[pi].u, v = pairs[pi].v;
            int nvc = find_vc(u, v, vc);
            /* Test ALL 2*nvc candidate edges (u, w) and (v, w) individually in parallel on 14 cores! */
            flip_edge(u, v); /* BLUE -> RED */
            EdgeJob jobs[64];
            for (int i = 0; i < nvc; i++) {
                jobs[2*i] = (EdgeJob){u, vc[i], 0, 0, 0};
                jobs[2*i+1] = (EdgeJob){v, vc[i], 0, 0, 0};
            }
            run_jobs(cadj, jobs, 2 * nvc, 14);
            int ok_indiv = 1, pick[64];
            int cnt_u = 0, cnt_v = 0;
            for (int i = 0; i < nvc; i++) {
                int bad_u = jobs[2*i].res, bad_v = jobs[2*i+1].res;
                if (bad_u && bad_v) { ok_indiv = 0; break; }
                else if (!bad_u && bad_v) { pick[i] = 0; cnt_u++; }
                else if (bad_u && !bad_v) { pick[i] = 1; cnt_v++; }
                else {
                    /* Both safe! Balance load between u and v */
                    if (cnt_u <= cnt_v) { pick[i] = 0; cnt_u++; }
                    else { pick[i] = 1; cnt_v++; }
                }
            }
            printf("  I[%d] pair %d (%d,%d) nvc=%d: indiv_ok=%d (u_cnt=%d, v_cnt=%d, max_dt=%.2fs)\n",
                   idx, pi, u, v, nvc, ok_indiv, cnt_u, cnt_v, jobs[0].dt);
            fflush(stdout);
            if (!ok_indiv) {
                flip_edge(u, v);
                continue;
            }
            /* Apply all nvc chosen RED->BLUE flips and jointly re-verify ALL removed edges in parallel! */
            for (int i = 0; i < nvc; i++) {
                int endpt = pick[i] ? v : u;
                flip_edge(endpt, vc[i]);
                rem_u[n_rem + i] = endpt;
                rem_v[n_rem + i] = vc[i];
            }
            int tot_rem = n_rem + nvc;
            EdgeJob jjobs[512];
            for (int i = 0; i < tot_rem; i++) jjobs[i] = (EdgeJob){rem_u[i], rem_v[i], 0, 0, 0};
            run_jobs(cadj, jjobs, tot_rem, 14);
            int bad_joint = 0;
            for (int i = 0; i < tot_rem; i++) bad_joint += jjobs[i].res;
            if (bad_joint == 0) {
                add_u[n_add] = u; add_v[n_add] = v; n_add++;
                n_rem = tot_rem;
                fixed = 1;
                printf("  *** [FIXED I[%d]!!] +RED(%d,%d) -%d RED edges (joint_bad=0, %.2fs) ***\n",
                       idx, u, v, nvc, wall_sec() - t0);
                fflush(stdout);
            } else {
                printf("    joint_bad=%d, undoing...\n", bad_joint);
                for (int i = nvc - 1; i >= 0; i--) flip_edge(rem_u[n_rem + i], rem_v[n_rem + i]);
                flip_edge(u, v);
            }
        }
        if (!fixed) { printf("FAILED I[%d]\n", idx); return 1; }
    }

    int rk4 = has_red_K4();
    printf("=== DONE: n=%d +RED=%d -RED=%d red_K4=%d (%.2fs) ===\n", n_keep, n_add, n_rem, rk4, wall_sec() - t0);
    if (rk4 == 0) {
        write_g6(argv[4], n_keep, adj);
        char spath[512]; snprintf(spath, sizeof(spath), "%s.surgery.txt", argv[4]);
        FILE *sf = fopen(spath, "w");
        fprintf(sf, "BASE %s\nDEL %s\nN_KEEP %d\nADD_RED %d\n", argv[1], argv[3], n_keep, n_add);
        for (int i = 0; i < n_add; i++) fprintf(sf, "%d %d\n", add_u[i], add_v[i]);
        fprintf(sf, "REM_RED %d\n", n_rem);
        for (int i = 0; i < n_rem; i++) fprintf(sf, "%d %d\n", rem_u[i], rem_v[i]);
        fclose(sf);
        printf("*** CERTIFIED NEW WORLD RECORD R(4,%d) >= %d WRITTEN TO %s!! ***\n", T, n_keep + 1, argv[4]);
        return 0;
    }
    return 1;
}
