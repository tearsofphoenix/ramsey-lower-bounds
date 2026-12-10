/*
 * find_M2.c - High-speed Iterated Local Search (ILS) with blue-triangle filtering
 * and 1-for-k plateau swaps to find maximum (KF, TF)-free induced subgraphs M in G.
 *
 * Usage: ./find_M2 <G.g6|paley:p> <KF> <TF> <secs> <out.txt> [seed]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 1280
#define NW 20

typedef struct { uint64_t w[NW]; } bs_t;
static inline void bs_zero(bs_t *a){ memset(a, 0, sizeof(bs_t)); }
static inline void bs_set(bs_t *a, int i){ a->w[i>>6] |= 1ULL<<(i&63); }
static inline void bs_clr(bs_t *a, int i){ a->w[i>>6] &= ~(1ULL<<(i&63)); }
static inline int  bs_get(const bs_t *a, int i){ return (int)((a->w[i>>6]>>(i&63))&1ULL); }
static inline int  bs_empty(const bs_t *a){ uint64_t x=0; for(int i=0;i<NW;i++) x|=a->w[i]; return x==0; }
static inline int  bs_first(const bs_t *a){ for(int i=0;i<NW;i++) if(a->w[i]) return (i<<6)+__builtin_ctzll(a->w[i]); return -1; }

static int N, KF, TF;
static bs_t adj[MAXN], non[MAXN], allV;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int read_G(const char *path) {
    if (strncmp(path, "paley:", 6) == 0) {
        int p = atoi(path + 6);
        N = p; bs_zero(&allV);
        for (int i=0;i<p;i++) { bs_zero(&adj[i]); bs_set(&allV, i); }
        int qr[MAXN]; memset(qr, 0, sizeof(qr));
        for (int x=1;x<p;x++) qr[(x*x)%p] = 1;
        for (int i=0;i<p;i++) for (int j=0;j<p;j++) if (i!=j && qr[(j-i+p)%p]) bs_set(&adj[i], j);
    } else {
        FILE *f = fopen(path, "r"); if (!f) { perror(path); return -1; }
        static char buf[1048576]; if (!fgets(buf, sizeof(buf), f)) { fclose(f); return -1; }
        fclose(f);
        char *p = buf; if (strncmp(p, ">>graph6<<", 10)==0) p += 10;
        int n;
        if ((unsigned char)*p != 126) { n = (unsigned char)*p++ - 63; }
        else { p++; n = (((unsigned char)p[0]-63)<<12)|(((unsigned char)p[1]-63)<<6)|((unsigned char)p[2]-63); p += 3; }
        N = n; bs_zero(&allV);
        for (int i=0;i<n;i++) { bs_zero(&adj[i]); bs_set(&allV, i); }
        int bit=0, val=0;
        for (int j=1;j<n;j++) for (int i=0;i<j;i++) {
            if (!bit) { val = (unsigned char)*p++ - 63; bit = 6; }
            bit--;
            if ((val>>bit)&1) { bs_set(&adj[i], j); bs_set(&adj[j], i); }
        }
    }
    for (int i=0;i<N;i++) {
        for (int w=0;w<NW;w++) non[i].w[w] = allV.w[w] & ~adj[i].w[w];
        bs_clr(&non[i], i);
    }
    return N;
}

static uint64_t rng_s[2] = { 0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL };
static inline uint64_t xorshift(void){ uint64_t x=rng_s[0], y=rng_s[1]; rng_s[0]=y; x^=x<<23; rng_s[1]=x^y^(x>>17)^(y>>26); return rng_s[1]+y; }
static inline int rnd_int(int n){ return (int)(xorshift() % (uint64_t)n); }

static int S_verts[64], S_sz;
static uint64_t S_red[64], S_blue[64];

static int small_has_clique(const uint64_t *A, uint64_t P, int need) {
    if (need <= 0) return 1;
    if (__builtin_popcountll(P) < need) return 0;
    if (need == 1) return P != 0;
    if (need == 2) {
        uint64_t t = P;
        while (t) { int i = __builtin_ctzll(t); t &= t - 1; if (A[i] & P) return 1; }
        return 0;
    }
    while (__builtin_popcountll(P) >= need) {
        int i = __builtin_ctzll(P); P &= P - 1;
        if (small_has_clique(A, P & A[i], need - 1)) return 1;
    }
    return 0;
}

static int can_add_v(int v) {
    uint64_t rmask = 0, bmask = 0;
    for (int i = 0; i < S_sz; i++) {
        if (S_verts[i] == v) return 0;
        if (bs_get(&adj[v], S_verts[i])) rmask |= (1ULL << i);
        else bmask |= (1ULL << i);
    }
    if (small_has_clique(S_blue, bmask, TF - 1)) return 0;
    if (small_has_clique(S_red, rmask, KF - 1)) return 0;
    return 1;
}

static void add_v(int v) {
    int idx = S_sz++;
    S_verts[idx] = v;
    S_red[idx] = 0; S_blue[idx] = 0;
    for (int i = 0; i < idx; i++) {
        if (bs_get(&adj[v], S_verts[i])) {
            S_red[idx] |= (1ULL << i); S_red[i] |= (1ULL << idx);
        } else {
            S_blue[idx] |= (1ULL << i); S_blue[i] |= (1ULL << idx);
        }
    }
}

static void rebuild_S(const int *vs, int n) {
    S_sz = 0;
    for (int i = 0; i < n; i++) add_v(vs[i]);
}

static int S_red_edges(void) {
    int e = 0;
    for (int i = 0; i < S_sz; i++) e += __builtin_popcountll(S_red[i]);
    return e / 2;
}

static int get_cands(int *out) {
    bs_t ok = allV;
    for (int i = 0; i < S_sz; i++) bs_clr(&ok, S_verts[i]);
    if (TF == 3) {
        for (int i = 0; i < S_sz; i++) {
            uint64_t bm = S_blue[i] >> (i + 1);
            int base = i + 1;
            while (bm) {
                int j = base + __builtin_ctzll(bm);
                bm &= bm - 1;
                const bs_t *ni = &non[S_verts[i]], *nj = &non[S_verts[j]];
                for (int w = 0; w < NW; w++) ok.w[w] &= ~(ni->w[w] & nj->w[w]);
            }
        }
    } else if (TF == 4) {
        /* Pre-filter using blue triangles in S! */
        for (int i = 0; i < S_sz; i++) {
            uint64_t bm = S_blue[i] & ~((1ULL << (i + 1)) - 1ULL);
            while (bm) {
                int j = __builtin_ctzll(bm);
                bm &= bm - 1;
                uint64_t cm = S_blue[i] & S_blue[j] & ~((1ULL << (j + 1)) - 1ULL);
                if (!cm) continue;
                bs_t nij;
                const bs_t *ni = &non[S_verts[i]], *nj = &non[S_verts[j]];
                for (int w = 0; w < NW; w++) nij.w[w] = ni->w[w] & nj->w[w];
                while (cm) {
                    int l = __builtin_ctzll(cm);
                    cm &= cm - 1;
                    const bs_t *nl = &non[S_verts[l]];
                    for (int w = 0; w < NW; w++) ok.w[w] &= ~(nij.w[w] & nl->w[w]);
                }
            }
        }
    }
    int cnt = 0;
    while (!bs_empty(&ok)) {
        int v = bs_first(&ok); bs_clr(&ok, v);
        if (can_add_v(v)) out[cnt++] = v;
    }
    return cnt;
}

static int g_bias_mode = 1;

static void greedy_extend(int *cands) {
    while (S_sz < 63) {
        int nc = get_cands(cands);
        if (nc == 0) break;
        int best_v = cands[rnd_int(nc)];
        if (nc > 1 && g_bias_mode != 0 && rnd_int(4) != 0) {
            int nsamp = (nc < 24) ? nc : 24;
            int bsc = -1000000;
            for (int s = 0; s < nsamp; s++) {
                int v = (nc <= 24) ? cands[s] : cands[rnd_int(nc)];
                int rdeg = 0;
                for (int i = 0; i < S_sz; i++) if (bs_get(&adj[v], S_verts[i])) rdeg++;
                int sc = (g_bias_mode > 0) ? (rdeg * g_bias_mode + rnd_int(4)) : (-rdeg + rnd_int(4));
                if (sc > bsc) { bsc = sc; best_v = v; }
            }
        }
        add_v(best_v);
    }
}

/* Try 1-for-2 improvement and 1-for-1 plateau walk */
static void local_improve(int *cands, int max_plateau) {
    int plateau = 0;
    while (plateau < max_plateau) {
        int improved = 0;
        int perm[64];
        for (int i = 0; i < S_sz; i++) perm[i] = i;
        for (int i = S_sz - 1; i > 0; i--) {
            int j = rnd_int(i + 1);
            int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        }
        int orig_sz = S_sz;
        int orig_vs[64];
        memcpy(orig_vs, S_verts, orig_sz * sizeof(int));

        int swap_found = 0;
        int swap_vs[64];
        int swap_re = -1;

        for (int pi = 0; pi < orig_sz; pi++) {
            int drop_idx = perm[pi];
            int dropped_v = orig_vs[drop_idx];
            int tmp[64], ntmp = 0;
            for (int i = 0; i < orig_sz; i++) if (i != drop_idx) tmp[ntmp++] = orig_vs[i];
            rebuild_S(tmp, ntmp);
            int nc = get_cands(cands);
            /* Filter out dropped_v */
            int alt[MAXN], nalt = 0;
            for (int i = 0; i < nc; i++) if (cands[i] != dropped_v) alt[nalt++] = cands[i];
            if (nalt == 0) continue;

            /* Try adding an alternative and extending! */
            int tries = (nalt < 4) ? nalt : 4;
            for (int t = 0; t < tries; t++) {
                int av = (nalt <= 4) ? alt[t] : alt[rnd_int(nalt)];
                rebuild_S(tmp, ntmp);
                add_v(av);
                greedy_extend(cands);
                if (S_sz > orig_sz) {
                    improved = 1;
                    break;
                }
                if (S_sz == orig_sz) {
                    int re = S_red_edges();
                    if (!swap_found || re > swap_re || (re == swap_re && rnd_int(3) == 0)) {
                        swap_found = 1;
                        swap_re = re;
                        memcpy(swap_vs, S_verts, orig_sz * sizeof(int));
                    }
                }
            }
            if (improved) break;
        }

        if (improved) {
            plateau = 0;
        } else if (swap_found) {
            rebuild_S(swap_vs, orig_sz);
            plateau++;
        } else {
            rebuild_S(orig_vs, orig_sz);
            break;
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <G.g6|paley:p> <KF> <TF> <secs> <out.txt> [seed]\n", argv[0]);
        return 1;
    }
    if (read_G(argv[1]) < 0) return 1;
    KF = atoi(argv[2]);
    TF = atoi(argv[3]);
    double max_sec = atof(argv[4]);
    const char *outp = argv[5];
    uint64_t seed = (argc > 6) ? (uint64_t)atoll(argv[6]) : (uint64_t)time(NULL);
    if (argc > 7) g_bias_mode = atoi(argv[7]);
    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= (seed + 13) * 0xbf58476d1ce4e5b9ULL;
    for (int i=0;i<20;i++) xorshift();

    int best_sz = 0, best_re = -1, best_vs[64];
    int pool_vs[64][64], pool_sz[64], pool_n = 0;
    int cands[MAXN];
    double t0 = now_sec();
    uint64_t iters = 0;

    printf("find_M2: %s (N=%d), forbid K_%d red & K_%d blue, secs=%.1f, seed=%llu\n",
           argv[1], N, KF, TF, max_sec, (unsigned long long)seed);
    fflush(stdout);

    while (now_sec() - t0 < max_sec) {
        iters++;
        if (iters <= 30 || iters % 6 == 0 || pool_n == 0) {
            S_sz = 0;
            add_v(rnd_int(N));
            greedy_extend(cands);
        } else {
            int pi = (rnd_int(2) == 0 && best_sz > 0) ? -1 : rnd_int(pool_n);
            int bsz = (pi < 0) ? best_sz : pool_sz[pi];
            int *bvs = (pi < 0) ? best_vs : pool_vs[pi];
            int tmp[64]; memcpy(tmp, bvs, bsz * sizeof(int));
            int d = 2 + rnd_int(bsz > 7 ? 6 : (bsz > 2 ? bsz - 2 : 1));
            for (int r = 0; r < d && bsz > 1; r++) {
                int idx = rnd_int(bsz);
                tmp[idx] = tmp[--bsz];
            }
            rebuild_S(tmp, bsz);
            greedy_extend(cands);
        }

        if (S_sz >= best_sz - 2) {
            local_improve(cands, (S_sz >= best_sz - 1) ? 8 : 3);
        }

        int re = S_red_edges();
        if (S_sz > best_sz || (S_sz == best_sz && re > best_re)) {
            uint64_t allS = (S_sz == 64) ? ~0ULL : ((1ULL << S_sz) - 1ULL);
            if (small_has_clique(S_red, allS, KF) || small_has_clique(S_blue, allS, TF)) {
                fprintf(stderr, "BUG in find_M2!\n"); exit(2);
            }
            best_sz = S_sz; best_re = re;
            memcpy(best_vs, S_verts, S_sz * sizeof(int));
            double dens = (double)re / (S_sz * (S_sz - 1) / 2.0);
            printf("[%.1fs it=%llu] *** NEW BEST |M|=%d (edges=%d, dens=%.3f) ***\n",
                   now_sec() - t0, (unsigned long long)iters, best_sz, best_re, dens);
            fflush(stdout);
            FILE *f = fopen(outp, "w");
            if (f) {
                fprintf(f, "%d\n", best_sz);
                for (int i=0;i<best_sz;i++) fprintf(f, "%s%d", i?",":"", best_vs[i]);
                fprintf(f, "\n");
                fclose(f);
            }
        }
        if (pool_n < 64) {
            pool_sz[pool_n] = S_sz;
            memcpy(pool_vs[pool_n], S_verts, S_sz * sizeof(int));
            pool_n++;
        } else {
            int wi = 0;
            for (int i=1;i<64;i++) if (pool_sz[i] < pool_sz[wi]) wi = i;
            if (S_sz >= pool_sz[wi]) {
                pool_sz[wi] = S_sz;
                memcpy(pool_vs[wi], S_verts, S_sz * sizeof(int));
            }
        }
    }
    printf("DONE (%llu iters). FINAL BEST |M| = %d (edges=%d)\n", (unsigned long long)iters, best_sz, best_re);
    return 0;
}
