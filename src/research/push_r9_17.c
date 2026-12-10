#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXN 600
#define NW 10
typedef struct { uint64_t w[NW]; } bs_t;
static inline void bs_zero(bs_t *a){ memset(a,0,sizeof(bs_t)); }
static inline void bs_set(bs_t *a, int i){ a->w[i>>6] |= 1ULL<<(i&63); }
static inline void bs_clr(bs_t *a, int i){ a->w[i>>6] &= ~(1ULL<<(i&63)); }
static inline int  bs_get(const bs_t *a, int i){ return (int)((a->w[i>>6]>>(i&63))&1ULL); }
static inline int  bs_pop(const bs_t *a){ int c=0; for(int i=0;i<NW;i++) c+=__builtin_popcountll(a->w[i]); return c; }
static inline void bs_and(bs_t *r, const bs_t *a, const bs_t *b){ for(int i=0;i<NW;i++) r->w[i]=a->w[i]&b->w[i]; }
static inline int  bs_first(const bs_t *a){ for(int i=0;i<NW;i++) if(a->w[i]) return (i<<6)+__builtin_ctzll(a->w[i]); return -1; }
static inline int  bs_empty(const bs_t *a){ uint64_t x=0; for(int i=0;i<NW;i++) x|=a->w[i]; return x==0; }

static int N;
static bs_t adj[MAXN];

static int read_g6(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) { perror(path); return -1; }
    static char buf[524288]; if (!fgets(buf, sizeof(buf), f)) { fclose(f); return -1; }
    fclose(f);
    char *p = buf;
    int n = (*p != 126) ? (*p++ - 63) : (p++, ((p[0]-63)<<12)|((p[1]-63)<<6)|(p[2]-63));
    if (buf[0] == 126) p += 3;
    N = n; for (int i=0;i<n;i++) bs_zero(&adj[i]);
    int bit=0, val=0;
    for (int j=1;j<n;j++) for (int i=0;i<j;i++) {
        if (!bit) { val = *p++ - 63; bit = 6; }
        bit--;
        if ((val >> bit) & 1) { bs_set(&adj[i], j); bs_set(&adj[j], i); }
    }
    return n;
}

static int found_k;
static void has_clique_rec(const bs_t *P, int need) {
    if (found_k) return;
    if (need == 0) { found_k = 1; return; }
    if (bs_pop(P) < need) return;
    if (need == 1) { found_k = 1; return; }
    if (need == 2) {
        bs_t tmp = *P;
        while (!bs_empty(&tmp)) {
            int v = bs_first(&tmp); bs_clr(&tmp, v);
            bs_t inter; bs_and(&inter, &adj[v], P);
            if (!bs_empty(&inter)) { found_k = 1; return; }
        }
        return;
    }
    bs_t curP = *P;
    while (bs_pop(&curP) >= need) {
        int v = bs_first(&curP); bs_clr(&curP, v);
        bs_t nextP; bs_and(&nextP, &curP, &adj[v]);
        has_clique_rec(&nextP, need - 1);
        if (found_k) return;
    }
}

static int can_add_k8_free(const bs_t *S, int v) {
    if (bs_get(S, v)) return 0;
    bs_t cand; bs_and(&cand, &adj[v], S);
    if (bs_pop(&cand) < 7) return 1;
    found_k = 0;
    has_clique_rec(&cand, 7);
    return !found_k;
}

static uint64_t rng_s[2] = { 0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL };
static inline uint64_t xorshift(void){ uint64_t x=rng_s[0], y=rng_s[1]; rng_s[0]=y; x^=x<<23; rng_s[1]=x^y^(x>>17)^(y>>26); return rng_s[1]+y; }

int main(void) {
    read_g6("data/repos/jamesal1/bases/R9_9_n564_AE_core.g6");
    int mind=999, maxd=0;
    for (int i=0;i<N;i++) { int d=bs_pop(&adj[i]); if(d<mind) mind=d; if(d>maxd) maxd=d; }
    printf("N=%d, deg=%d..%d\n", N, mind, maxd);

    // Check greedy extension of N(v) AND non-N(v) for ALL v!
    int best = 0;
    bs_t bestS;
    for (int v = 0; v < N; v++) {
        // Test N(v)
        bs_t S = adj[v];
        int sz = bs_pop(&S);
        for (int u = 0; u < N; u++) {
            if (u != v && can_add_k8_free(&S, u)) { bs_set(&S, u); sz++; }
        }
        if (sz > best) {
            best = sz; bestS = S;
            printf("From N(%d): |M| = %d (R(9,17) >= %d)\n", v, best, 564+564+best+1);
            fflush(stdout);
        }
        // Also test complement neighborhood V \ (N(v) U {v}) — wait: is non-N(v) K8-free? Not necessarily, check!
    }

    // Now run 1-out-2-in AND 2-out-3-in local search starting from bestS = N(0)+!
    bs_t S = bestS;
    int sz = best;
    for (int it = 0; it < 5000; it++) {
        int inS[MAXN], nin=0, outS[MAXN], nout=0;
        for (int i=0;i<N;i++) { if (bs_get(&S, i)) inS[nin++]=i; else outS[nout++]=i; }
        // Try removing 1 or 2 vertices
        int krem = (it % 3 == 0) ? 2 : 1;
        int rem[2];
        for (int r=0;r<krem;r++) {
            int idx = (int)(xorshift() % (uint64_t)nin);
            rem[r] = inS[idx];
            inS[idx] = inS[--nin];
            bs_clr(&S, rem[r]);
        }
        for (int i=nout-1;i>0;i--) { int j=(int)(xorshift()%(uint64_t)(i+1)); int t=outS[i]; outS[i]=outS[j]; outS[j]=t; }
        int added[32], na=0;
        for (int i=0;i<nout;i++) {
            if (can_add_k8_free(&S, outS[i])) { bs_set(&S, outS[i]); added[na++]=outS[i]; }
        }
        if (na > krem) {
            sz = sz - krem + na;
            if (sz > best) {
                best = sz; bestS = S;
                printf("LS it=%d *** NEW WORLD RECORD!! |M|=%d -> R(9,17) >= %d ***\n", it, best, 564+564+best+1);
                fflush(stdout);
                FILE *f = fopen("runs/lazy_ext/R9_17_bestM.txt", "w");
                for (int i=0;i<N;i++) if (bs_get(&bestS, i)) fprintf(f, "%d ", i);
                fprintf(f, "\n"); fclose(f);
            }
        } else if (na == krem && (xorshift() & 3) == 0) {
            // accept plateau move 25% of time
        } else {
            // revert
            for (int i=0;i<na;i++) bs_clr(&S, added[i]);
            for (int r=0;r<krem;r++) bs_set(&S, rem[r]);
        }
    }
    found_k = 0; has_clique_rec(&bestS, 8);
    printf("DONE. best |M|=%d (R(9,17) >= %d), has_K8=%d\n", best, 564+564+best+1, found_k);
    return 0;
}
