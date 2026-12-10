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
static inline int  bs_pop(const bs_t *a){ int c=0; for(int i=0;i<NW;i++) c+=__builtin_popcountll(a->w[i]); return c; }
static inline int  bs_empty(const bs_t *a){ uint64_t x=0; for(int i=0;i<NW;i++) x|=a->w[i]; return x==0; }
static inline void bs_and(bs_t *r, const bs_t *a, const bs_t *b){ for(int i=0;i<NW;i++) r->w[i]=a->w[i]&b->w[i]; }
static inline int  bs_first(const bs_t *a){ for(int i=0;i<NW;i++) if(a->w[i]) return (i<<6)+__builtin_ctzll(a->w[i]); return -1; }

static int N, KF, TF; // forbid K_{KF} in red and K_{TF} in blue (independent set of size TF)
static bs_t adj[MAXN], non[MAXN], allV;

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
        int n = (*p != 126) ? (*p++ - 63) : (p++, ((p[0]-63)<<12)|((p[1]-63)<<6)|(p[2]-63));
        if (buf[0] == 126) p += 3;
        N = n; bs_zero(&allV);
        for (int i=0;i<n;i++) { bs_zero(&adj[i]); bs_set(&allV, i); }
        int bit=0, val=0;
        for (int j=1;j<n;j++) for (int i=0;i<j;i++) {
            if (!bit) { val = *p++ - 63; bit = 6; }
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

// Small induced set S (|S| <= 64) checked via 64-bit bitset!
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

// Compute mask of all vertices in G that can legally be added to current S!
static int get_cands(int *out) {
    // Fast pre-filter using blue non-edges if TF == 3 (every pair of non-adjacent vertices in S forbids their common non-neighbors!)
    bs_t ok = allV;
    for (int i = 0; i < S_sz; i++) bs_clr(&ok, S_verts[i]);
    if (TF == 3) {
        for (int i = 0; i < S_sz; i++) {
            uint64_t bm = S_blue[i] >> (i + 1);
            int j = i + 1;
            while (bm) {
                int step = __builtin_ctzll(bm);
                int jj = j + step;
                bm &= bm - 1;
                // No vertex can be non-adjacent to both S_verts[i] and S_verts[jj]!
                const bs_t *ni = &non[S_verts[i]], *nj = &non[S_verts[jj]];
                for (int w = 0; w < NW; w++) ok.w[w] &= ~(ni->w[w] & nj->w[w]);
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

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <G.g6|paley:p> <k_forb> <t_forb> <secs> <out.txt> [seed]\n", argv[0]);
        return 1;
    }
    if (read_G(argv[1]) < 0) return 1;
    KF = atoi(argv[2]);
    TF = atoi(argv[3]);
    int secs = atoi(argv[4]);
    const char *outp = argv[5];
    uint64_t seed = (argc > 6) ? (uint64_t)atoll(argv[6]) : (uint64_t)time(NULL);
    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= (seed + 13) * 0xbf58476d1ce4e5b9ULL;
    for (int i=0;i<20;i++) xorshift();

    printf("find_M: %s (N=%d), forbid K_%d red & K_%d blue, secs=%d\n", argv[1], N, KF, TF, secs);
    fflush(stdout);

    int best_sz = 0, best_vs[64];
    int pool_vs[64][64], pool_sz[64], pool_n = 0;
    int cands[MAXN];
    time_t t0 = time(NULL);
    uint64_t iters = 0;

    while (time(NULL) - t0 < secs) {
        iters++;
        if (iters <= 100 || iters % 8 == 0 || pool_n == 0) {
            S_sz = 0;
            add_v(0); // vertex-transitive or random start
            if (iters % 2 == 1) { S_sz = 0; add_v(rnd_int(N)); }
        } else {
            int pi = (rnd_int(2) == 0 && best_sz > 0) ? -1 : rnd_int(pool_n);
            int bsz = (pi < 0) ? best_sz : pool_sz[pi];
            int *bvs = (pi < 0) ? best_vs : pool_vs[pi];
            int tmp[64]; memcpy(tmp, bvs, bsz * sizeof(int));
            int d = 1 + rnd_int(bsz > 6 ? 6 : bsz - 1);
            for (int r = 0; r < d; r++) {
                int idx = rnd_int(bsz);
                tmp[idx] = tmp[--bsz];
            }
            rebuild_S(tmp, bsz);
        }

        // Greedy extend with lookahead / degree bias
        while (S_sz < 63) {
            int nc = get_cands(cands);
            if (nc == 0) break;
            // Pick vertex maximizing red-degree into S (fewer blue edges = fewer blue triangles!)
            int best_v = cands[rnd_int(nc)];
            if (nc > 1 && rnd_int(3) != 0) {
                int nsamp = (nc < 20) ? nc : 20;
                int bsc = -1;
                for (int s = 0; s < nsamp; s++) {
                    int v = cands[rnd_int(nc)];
                    int rdeg = 0;
                    for (int i = 0; i < S_sz; i++) if (bs_get(&adj[v], S_verts[i])) rdeg++;
                    int sc = (TF == 3) ? rdeg : (rdeg + rnd_int(3));
                    if (sc > bsc) { bsc = sc; best_v = v; }
                }
            }
            add_v(best_v);
        }

        if (S_sz > best_sz) {
            // Double check!
            uint64_t allS = (S_sz == 64) ? ~0ULL : ((1ULL << S_sz) - 1ULL);
            int rk = small_has_clique(S_red, allS, KF);
            int bk = small_has_clique(S_blue, allS, TF);
            if (rk || bk) { fprintf(stderr, "BUG rk=%d bk=%d\n", rk, bk); exit(2); }
            best_sz = S_sz;
            memcpy(best_vs, S_verts, S_sz * sizeof(int));
            printf("[%lds] *** NEW BEST |M| = %d *** verts: [", (long)(time(NULL)-t0), best_sz);
            for (int i=0;i<best_sz;i++) printf("%s%d", i?", ":"", best_vs[i]);
            printf("]\n");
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
    printf("DONE (%llu iters). FINAL BEST |M| = %d\n", (unsigned long long)iters, best_sz);
    return 0;
}
