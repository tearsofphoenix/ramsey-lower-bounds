/*
 * circ_probe.c — Fast affine-orbit enumerator + bitset greedy/SA hitting-set solver
 * for thinning circulant Ramsey graphs B(s, t+1; N) -> B'(s, t; N - |D|).
 *
 * Usage:
 *   ./circ_probe base.g6 t_target [time_sec=0] [seed=1] [out_del.txt] [init_del.txt]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXN 640
#define MAXW 10
#define MAXT 40

typedef struct { uint64_t w[MAXW]; } bs;

static int N, NW, T_TAR;
static bs adj[MAXN], cadj[MAXN], ALL_MASK;
static int S_set[MAXN], ns;
static int mults[MAXN], nmult;

static inline int modn(long x) { long r = x % N; return (int)(r < 0 ? r + N : r); }
static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

static inline void bs_zero(bs *a) { for (int i = 0; i < NW; i++) a->w[i] = 0; }
static inline void bs_set(bs *a, int v) { a->w[v >> 6] |= 1ULL << (v & 63); }
static inline void bs_del(bs *a, int v) { a->w[v >> 6] &= ~(1ULL << (v & 63)); }
static inline int bs_has(const bs *a, int v) { return (int)((a->w[v >> 6] >> (v & 63)) & 1ULL); }
static inline int bs_first(const bs *a) {
    for (int i = 0; i < NW; i++) if (a->w[i]) return (i << 6) + __builtin_ctzll(a->w[i]);
    return -1;
}
static inline int bs_pop(const bs *a) {
    int c = 0;
    for (int i = 0; i < NW; i++) c += __builtin_popcountll(a->w[i]);
    return c;
}
static inline void bs_and(bs *dst, const bs *a, const bs *b) {
    for (int i = 0; i < NW; i++) dst->w[i] = a->w[i] & b->w[i];
}

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static void read_g6(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = malloc(sz + 2);
    sz = fread(buf, 1, sz, f);
    buf[sz] = 0;
    fclose(f);

    unsigned char *p = (unsigned char *)buf;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    if (*p == '>') { while (*p && *p != '<') p++; if (*p) p += 2; }
    int idx = 0;
    if (p[0] == 126) {
        N = ((p[1] - 63) << 12) | ((p[2] - 63) << 6) | (p[3] - 63);
        idx = 4;
    } else {
        N = p[0] - 63;
        idx = 1;
    }
    if (N > MAXN) { fprintf(stderr, "N=%d > MAXN=%d\n", N, MAXN); exit(2); }
    NW = (N + 63) / 64;
    bs_zero(&ALL_MASK);
    for (int i = 0; i < N; i++) { bs_zero(&adj[i]); bs_zero(&cadj[i]); bs_set(&ALL_MASK, i); }

    int bit = 0, byte = 0;
    for (int j = 1; j < N; j++) {
        for (int i = 0; i < j; i++) {
            if (bit == 0) { byte = p[idx++] - 63; bit = 6; }
            bit--;
            if ((byte >> bit) & 1) { bs_set(&adj[i], j); bs_set(&adj[j], i); }
        }
    }
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            if (i != j && !bs_has(&adj[i], j)) bs_set(&cadj[i], j);
    free(buf);
}

/* Store canonical translation-orbit templates of independent T_TAR-sets */
typedef struct {
    uint16_t v[MAXT];
    uint64_t hash;
} Tmpl;

static Tmpl *tmpls = NULL;
static int n_tmpls = 0, cap_tmpls = 0;
static int *htab = NULL;
static int hmask = 0;

static void ht_init(int bits) {
    int sz = 1 << bits;
    hmask = sz - 1;
    htab = malloc(sz * sizeof(int));
    memset(htab, -1, sz * sizeof(int));
}

static void ht_rehash(void) {
    int new_sz = (hmask + 1) * 2;
    hmask = new_sz - 1;
    free(htab);
    htab = malloc(new_sz * sizeof(int));
    memset(htab, -1, new_sz * sizeof(int));
    for (int i = 0; i < n_tmpls; i++) {
        int slot = (int)(tmpls[i].hash & (uint64_t)hmask);
        while (htab[slot] != -1) slot = (slot + 1) & hmask;
        htab[slot] = i;
    }
}

static void sort_u16(uint16_t *a, int n) {
    for (int i = 1; i < n; i++) {
        uint16_t x = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] > x) { a[j + 1] = a[j]; j--; }
        a[j + 1] = x;
    }
}

/* Canonicalize a T_TAR-set under Z_N translations */
static void canon_shift(const uint16_t *sorted, uint16_t *out) {
    uint16_t tmp[MAXT];
    int best_i = 0;
    for (int i = 0; i < T_TAR; i++) {
        int base = sorted[i];
        int cmp = 0;
        if (i == 0) {
            for (int k = 0; k < T_TAR; k++) {
                int x = sorted[k] - base;
                if (x < 0) x += N;
                out[k] = (uint16_t)x;
            }
        } else {
            for (int k = 0; k < T_TAR; k++) {
                int x = sorted[(i + k) % T_TAR] - base;
                if (x < 0) x += N;
                tmp[k] = (uint16_t)x;
                if (cmp == 0 && tmp[k] != out[k]) cmp = (tmp[k] < out[k]) ? -1 : 1;
            }
            if (cmp < 0) {
                memcpy(out, tmp, T_TAR * sizeof(uint16_t));
                best_i = i;
            }
        }
    }
    (void)best_i;
}

static uint64_t hash_tmpl(const uint16_t *a) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < T_TAR; i++) {
        h ^= a[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void add_template_from_raw(const int *raw) {
    uint16_t s[MAXT], c[MAXT];
    for (int m = 0; m < nmult; m++) {
        long a = mults[m];
        for (int i = 0; i < T_TAR; i++) s[i] = (uint16_t)modn(a * raw[i]);
        sort_u16(s, T_TAR);
        canon_shift(s, c);
        uint64_t h = hash_tmpl(c);
        if ((n_tmpls + 1) * 2 > hmask) ht_rehash();
        int slot = (int)(h & (uint64_t)hmask);
        int dup = 0;
        while (htab[slot] != -1) {
            int idx = htab[slot];
            if (tmpls[idx].hash == h && memcmp(tmpls[idx].v, c, T_TAR * sizeof(uint16_t)) == 0) {
                dup = 1; break;
            }
            slot = (slot + 1) & hmask;
        }
        if (!dup) {
            if (n_tmpls == cap_tmpls) {
                cap_tmpls = cap_tmpls ? cap_tmpls * 2 : 1024;
                tmpls = realloc(tmpls, cap_tmpls * sizeof(Tmpl));
            }
            memcpy(tmpls[n_tmpls].v, c, T_TAR * sizeof(uint16_t));
            tmpls[n_tmpls].hash = h;
            htab[slot] = n_tmpls;
            n_tmpls++;
        }
    }
}

static int wit[MAXT];
static long raw_found = 0;
static long raw_cap = 500000;
static int hit_cap = 0;

static void enum_sets(int depth, bs cand) {
    if (hit_cap) return;
    if (depth == T_TAR) {
        raw_found++;
        add_template_from_raw(wit);
        if (raw_found >= raw_cap || n_tmpls >= 200000) hit_cap = 1;
        return;
    }
    int need = T_TAR - depth;
    if (bs_pop(&cand) < need) return;
    int order[MAXN], col[MAXN], m = 0, c = 0;
    bs rest = cand;
    while (bs_first(&rest) >= 0) {
        c++;
        bs q = rest;
        int v;
        while ((v = bs_first(&q)) >= 0) {
            bs_del(&q, v);
            bs_del(&rest, v);
            for (int i = 0; i < NW; i++) q.w[i] &= ~cadj[v].w[i];
            order[m] = v;
            col[m++] = c;
        }
    }
    for (int i = m - 1; i >= 0; i--) {
        if (col[i] < need) return;
        int v = order[i];
        wit[depth] = v;
        bs next;
        bs_and(&next, &cand, &cadj[v]);
        enum_sets(depth + 1, next);
        if (hit_cap) return;
        bs_del(&cand, v);
    }
}

/* Fast bitset check: count unhit (template, shift) pairs for deletion set isdel[] */
static bs rot_D[MAXN]; /* rot_D[r] has bit b set iff (b + r) mod N is in D */

static void build_rot_D(const uint8_t *isdel) {
    for (int r = 0; r < N; r++) {
        bs_zero(&rot_D[r]);
        for (int b = 0; b < N; b++) {
            int v = b + r; if (v >= N) v -= N;
            if (isdel[v]) bs_set(&rot_D[r], b);
        }
    }
}

static long count_unhit(const uint8_t *isdel) {
    build_rot_D(isdel);
    long unhit = 0;
    for (int k = 0; k < n_tmpls; k++) {
        bs h;
        bs_zero(&h);
        const uint16_t *tv = tmpls[k].v;
        for (int j = 0; j < T_TAR; j++) {
            const bs *rd = &rot_D[tv[j]];
            for (int w = 0; w < NW; w++) h.w[w] |= rd->w[w];
        }
        int pop = 0;
        for (int w = 0; w < NW; w++) pop += __builtin_popcountll((~h.w[w]) & ALL_MASK.w[w]);
        unhit += pop;
    }
    return unhit;
}

/* Greedy hitting set using exact unhit counts via vertex-gain */
static int greedy_hit(uint8_t *isdel) {
    memset(isdel, 0, N);
    int nd = 0;
    int gain[MAXN];
    /* Store per-template unhit bitsets */
    bs *unhit_bs = malloc((size_t)n_tmpls * sizeof(bs));
    for (int k = 0; k < n_tmpls; k++) unhit_bs[k] = ALL_MASK;
    long total_unhit = (long)n_tmpls * N;

    while (total_unhit > 0) {
        memset(gain, 0, N * sizeof(int));
        for (int k = 0; k < n_tmpls; k++) {
            bs u = unhit_bs[k];
            int b;
            while ((b = bs_first(&u)) >= 0) {
                bs_del(&u, b);
                const uint16_t *tv = tmpls[k].v;
                for (int j = 0; j < T_TAR; j++) {
                    int v = b + tv[j]; if (v >= N) v -= N;
                    gain[v]++;
                }
            }
        }
        int best_v = -1, best_g = 0;
        for (int v = 0; v < N; v++) {
            if (!isdel[v] && gain[v] > best_g) { best_g = gain[v]; best_v = v; }
        }
        if (best_v < 0) break;
        isdel[best_v] = 1;
        nd++;
        /* Update unhit_bs */
        for (int k = 0; k < n_tmpls; k++) {
            const uint16_t *tv = tmpls[k].v;
            for (int j = 0; j < T_TAR; j++) {
                int b = best_v - tv[j]; if (b < 0) b += N;
                if (bs_has(&unhit_bs[k], b)) {
                    bs_del(&unhit_bs[k], b);
                    total_unhit--;
                }
            }
        }
    }
    free(unhit_bs);
    return nd;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s base.g6 t_target [raw_cap=500000] [dump_tmpls.txt]\n", argv[0]);
        return 2;
    }
    double t0 = wall_sec();
    read_g6(argv[1]);
    T_TAR = atoi(argv[2]);
    if (argc >= 4) raw_cap = atol(argv[3]);
    const char *dump_path = (argc >= 5) ? argv[4] : NULL;

    /* Check circulant */
    ns = 0;
    for (int s = 1; s < N; s++) if (bs_has(&adj[0], s)) S_set[ns++] = s;
    int is_circ = 1;
    for (int i = 0; i < N && is_circ; i++)
        for (int j = 0; j < N && is_circ; j++)
            if (i != j && bs_has(&adj[i], j) != bs_has(&adj[0], modn(j - i))) is_circ = 0;
    if (!is_circ) {
        printf("%s: NOT a circulant (N=%d, deg0=%d)\n", argv[1], N, ns);
        return 1;
    }
    nmult = 0;
    for (int a = 1; a < N; a++) {
        if (gcd(a, N) != 1) continue;
        int ok = 1;
        for (int k = 0; k < ns && ok; k++) ok = bs_has(&adj[0], modn((long)a * S_set[k]));
        if (ok) mults[nmult++] = a;
    }
    ht_init(16);

    int seen[MAXN] = {0}, norb = 0;
    for (int d = 1; d < N; d++) {
        if (bs_has(&adj[0], d) || seen[d]) continue;
        for (int q = 0; q < nmult; q++) {
            seen[modn((long)mults[q] * d)] = 1;
            seen[modn(-(long)mults[q] * d)] = 1;
        }
        norb++;
        wit[0] = 0; wit[1] = d;
        bs cand;
        bs_and(&cand, &cadj[0], &cadj[d]);
        enum_sets(2, cand);
        if (hit_cap) break;
    }
    double t1 = wall_sec();
    printf("%s t=%d: N=%d deg=%d |M|=%d nonedge_orbits=%d raw=%ld tmpls=%d%s (%.2fs)",
           argv[1], T_TAR, N, ns, nmult, norb, raw_found, n_tmpls,
           hit_cap ? " [CAP!]" : "", t1 - t0);
    fflush(stdout);

    if (!hit_cap && n_tmpls > 0 && n_tmpls <= 50000) {
        uint8_t isdel[MAXN];
        int gd = greedy_hit(isdel);
        long chk = count_unhit(isdel);
        printf(" -> GREEDY |D|=%d => n_keep=%d (R>=%d) [chk=%ld, %.2fs]\n",
               gd, N - gd, N - gd + 1, chk, wall_sec() - t1);
        if (dump_path) {
            FILE *df = fopen(dump_path, "w");
            fprintf(df, "%d %d %d\n", N, T_TAR, n_tmpls);
            for (int k = 0; k < n_tmpls; k++) {
                for (int j = 0; j < T_TAR; j++) fprintf(df, "%u%c", tmpls[k].v[j], j + 1 == T_TAR ? '\n' : ' ');
            }
            fclose(df);
        }
    } else if (!hit_cap && n_tmpls == 0) {
        printf(" -> ALREADY K_%d-FREE!! (n=%d)\n", T_TAR, N);
    } else {
        printf("\n");
    }
    return 0;
}
