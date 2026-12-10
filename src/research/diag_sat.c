#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 512
#define NW 8
typedef struct { uint64_t w[NW]; } bs_t;
static inline void bs_zero(bs_t *a) { memset(a, 0, sizeof(bs_t)); }
static inline void bs_set(bs_t *a, int i) { a->w[i >> 6] |= (1ULL << (i & 63)); }
static inline void bs_clr(bs_t *a, int i) { a->w[i >> 6] &= ~(1ULL << (i & 63)); }
static inline int  bs_get(const bs_t *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline int  bs_empty(const bs_t *a) { uint64_t x=0; for(int i=0;i<NW;i++) x|=a->w[i]; return x==0; }
static inline int  bs_pop(const bs_t *a) { int c=0; for(int i=0;i<NW;i++) c+=__builtin_popcountll(a->w[i]); return c; }
static inline int  bs_first(const bs_t *a) { for(int i=0;i<NW;i++) if(a->w[i]) return (i<<6)+__builtin_ctzll(a->w[i]); return -1; }
static inline void bs_and(bs_t *r, const bs_t *a, const bs_t *b) { for(int i=0;i<NW;i++) r->w[i]=a->w[i]&b->w[i]; }
static inline void bs_andnot(bs_t *r, const bs_t *a, const bs_t *b) { for(int i=0;i<NW;i++) r->w[i]=a->w[i]&~b->w[i]; }
static inline int  bs_disjoint(const bs_t *a, const bs_t *b) { for(int i=0;i<NW;i++) if(a->w[i]&b->w[i]) return 0; return 1; }

static uint64_t rng_s[2] = { 123456789ULL, 987654321ULL };
static inline uint64_t xorshift(void) { uint64_t x=rng_s[0], y=rng_s[1]; rng_s[0]=y; x^=x<<23; rng_s[1]=x^y^(x>>17)^(y>>26); return rng_s[1]+y; }
static inline int rnd_int(int n) { return (int)(xorshift() % (uint64_t)n); }

static int N;
static bs_t adj[MAXN];

static int read_g6(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) return -1;
    static char buf[262144]; if (!fgets(buf, sizeof(buf), f)) { fclose(f); return -1; }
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
static int edge_is_k4_safe(int u, int v) {
    if (u==v || bs_get(&adj[u], v)) return 0;
    bs_t cn; bs_and(&cn, &adj[u], &adj[v]);
    bs_t tmp = cn;
    while (!bs_empty(&tmp)) { int x = bs_first(&tmp); bs_clr(&tmp, x); if (!bs_disjoint(&adj[x], &cn)) return 0; }
    return 1;
}
static int can_add_to_tri_free(const bs_t *S, int v) {
    if (bs_get(S, v)) return 0;
    bs_t ns; bs_and(&ns, &adj[v], S);
    bs_t tmp = ns;
    while (!bs_empty(&tmp)) { int x = bs_first(&tmp); bs_clr(&tmp, x); if (!bs_disjoint(&adj[x], &ns)) return 0; }
    return 1;
}

#define SW 6
typedef struct { uint64_t w[SW]; } sbs_t;
static sbs_t csub[384];
static int bbmc_found, bbmc_target;
static uint64_t bbmc_nodes, bbmc_lim;
static void bbmc_dfs(const sbs_t *P, int depth) {
    if (bbmc_found) return;
    if (bbmc_lim && ++bbmc_nodes > bbmc_lim) { bbmc_found = -1; return; }
    int need = bbmc_target - depth;
    if (need <= 0) { bbmc_found = 1; return; }
    int order[384], color[384], cnt = 0, col = 0;
    sbs_t U = *P;
    while (1) {
        uint64_t any = 0; for (int i=0;i<SW;i++) any |= U.w[i];
        if (!any) break;
        col++;
        sbs_t Q = U;
        while (1) {
            int v = -1; for (int i=0;i<SW;i++) if (Q.w[i]) { v=(i<<6)+__builtin_ctzll(Q.w[i]); break; }
            if (v < 0) break;
            U.w[v>>6] &= ~(1ULL<<(v&63)); Q.w[v>>6] &= ~(1ULL<<(v&63));
            for (int i=0;i<SW;i++) Q.w[i] &= ~csub[v].w[i];
            order[cnt] = v; color[cnt] = col; cnt++;
        }
    }
    sbs_t curP = *P;
    for (int idx = cnt-1; idx >= 0; idx--) {
        if (color[idx] < need) return;
        int v = order[idx];
        curP.w[v>>6] &= ~(1ULL<<(v&63));
        sbs_t nextP; int pop = 0;
        for (int i=0;i<SW;i++) { nextP.w[i] = curP.w[i] & csub[v].w[i]; pop += __builtin_popcountll(nextP.w[i]); }
        if (pop >= need - 1) { bbmc_dfs(&nextP, depth+1); if (bbmc_found) return; }
    }
}
static int has_indep_set(const bs_t *Vmask, int target, uint64_t lim) {
    int verts[384], vn = 0;
    bs_t tmp = *Vmask;
    while (!bs_empty(&tmp)) { int v = bs_first(&tmp); bs_clr(&tmp, v); verts[vn++] = v; }
    if (vn < target) return 0;
    int rdeg[384], perm[384];
    for (int i=0;i<vn;i++) { bs_t inter; bs_and(&inter, &adj[verts[i]], Vmask); rdeg[i]=bs_pop(&inter); perm[i]=i; }
    for (int i=1;i<vn;i++) { int k=perm[i], kd=rdeg[k], j=i-1; while(j>=0 && rdeg[perm[j]]>kd){perm[j+1]=perm[j];j--;} perm[j+1]=k; }
    int map[384]; for (int i=0;i<vn;i++) map[i] = verts[perm[i]];
    for (int i=0;i<vn;i++) memset(&csub[i], 0, sizeof(sbs_t));
    for (int i=0;i<vn;i++) for (int j=i+1;j<vn;j++) if (!bs_get(&adj[map[i]], map[j])) {
        csub[i].w[j>>6] |= 1ULL<<(j&63); csub[j].w[i>>6] |= 1ULL<<(i&63);
    }
    sbs_t P; memset(&P, 0, sizeof(sbs_t)); for (int i=0;i<vn;i++) P.w[i>>6] |= 1ULL<<(i&63);
    bbmc_found = 0; bbmc_target = target; bbmc_nodes = 0; bbmc_lim = lim;
    bbmc_dfs(&P, 0);
    return bbmc_found;
}

int main(int argc, char **argv) {
    read_g6(argv[1]);
    int t = atoi(argv[2]), base_n = atoi(argv[3]);
    // Print U edges
    printf("U edges (%d..%d):\n", base_n, N-1);
    for (int u=base_n; u<N; u++) {
        printf("  u=%d (deg=%d): U-nbrs=", u, bs_pop(&adj[u]));
        for (int v=base_n; v<N; v++) if (bs_get(&adj[u], v)) printf("%d ", v);
        printf("\n");
    }
    // Check base-only triangle-free S size!
    // What if S = {c0,c1,c2, t0} + maximal base?
    // First saturate ONLY t1, t2 (leave t0 UNSATURATED so t0 doesn't block S in base!!)
    int t0 = base_n, t1 = -1, t2 = -1;
    // Find degree-5 vertices
    int low[10], nl = 0;
    for (int u=base_n; u<N; u++) if (bs_pop(&adj[u]) <= 10) low[nl++] = u;
    t0 = low[0]; t1 = low[1]; t2 = low[2];
    printf("AHA! Keeping t0=%d unsaturated, saturating ONLY t1=%d and t2=%d!\n", t0, t1, t2);
    // Saturate t1 and t2 greedily into base
    int added = 0;
    for (int pass = 0; pass < 200; pass++) {
        int u = (pass % 2 == 0) ? t1 : t2;
        int best_v = -1;
        for (int v = 0; v < base_n; v++) {
            if (edge_is_k4_safe(u, v)) { best_v = v; break; }
        }
        if (best_v >= 0) { bs_set(&adj[u], best_v); bs_set(&adj[best_v], u); added++; }
    }
    printf("Saturated t1,t2: +%d edges. deg(t0)=%d, deg(t1)=%d, deg(t2)=%d\n",
           added, bs_pop(&adj[t0]), bs_pop(&adj[t1]), bs_pop(&adj[t2]));

    // Build S starting with {all clones, t0}
    bs_t S; bs_zero(&S);
    for (int u=base_n; u<N; u++) if (u != t1 && u != t2 && can_add_to_tri_free(&S, u)) bs_set(&S, u);
    printf("Initial S in U: size=%d\n", bs_pop(&S));
    int base_added = 0;
    for (int v=0; v<base_n; v++) {
        if (can_add_to_tri_free(&S, v)) { bs_set(&S, v); base_added++; }
    }
    printf("After greedy base extension: |S|=%d (+%d in base)\n", bs_pop(&S), base_added);
    bs_t Rbase; bs_zero(&Rbase);
    for (int v=0; v<base_n; v++) if (!bs_get(&S, v)) bs_set(&Rbase, v);
    for (int k = 0; k < 2; k++) {
        int u = (k==0) ? t1 : t2;
        bs_t sub; bs_andnot(&sub, &Rbase, &adj[u]);
        int res = has_indep_set(&sub, t - 2, 5000000ULL);
        printf("  u=%d: |Rbase \\ N(u)| = %d, need indep %d -> res=%d (nodes=%llu)\n",
               u, bs_pop(&sub), t-2, res, (unsigned long long)bbmc_nodes);
    }
    return 0;
}
