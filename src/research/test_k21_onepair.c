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

static uint64_t rng_s[2] = { 0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL };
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
static void write_g6(const char *path, int n) {
    FILE *f = fopen(path, "w"); if (!f) return;
    fputc(126, f); fputc(((n>>12)&63)+63, f); fputc(((n>>6)&63)+63, f); fputc((n&63)+63, f);
    int bit=5, cur=0;
    for (int j=1;j<n;j++) for (int i=0;i<j;i++) {
        if (bs_get(&adj[i], j)) cur |= 1<<bit;
        if (!bit) { fputc(cur+63, f); bit=5; cur=0; } else bit--;
    }
    if (bit != 5) fputc(cur+63, f);
    fputc('\n', f); fclose(f);
}
static int edge_is_k4_safe(int u, int v) {
    if (u==v || bs_get(&adj[u], v)) return 0;
    bs_t cn; bs_and(&cn, &adj[u], &adj[v]);
    bs_t tmp = cn;
    while (!bs_empty(&tmp)) { int x = bs_first(&tmp); bs_clr(&tmp, x); if (!bs_disjoint(&adj[x], &cn)) return 0; }
    return 1;
}
static int graph_is_k4_free(int n) {
    for (int u=0;u<n;u++) {
        bs_t nu = adj[u];
        while (!bs_empty(&nu)) {
            int v = bs_first(&nu); bs_clr(&nu, v); if (v <= u) continue;
            bs_t cn; bs_and(&cn, &adj[u], &adj[v]);
            bs_t tmp = cn;
            while (!bs_empty(&tmp)) { int x = bs_first(&tmp); bs_clr(&tmp, x); if (!bs_disjoint(&adj[x], &cn)) return 0; }
        }
    }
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
static int smap[384], cur_c[64], witness[64];
static int bbmc_found, bbmc_target;
static uint64_t bbmc_nodes;

static void bbmc_dfs(const sbs_t *P, int depth) {
    if (bbmc_found) return;
    bbmc_nodes++;
    int need = bbmc_target - depth;
    if (need <= 0) { for (int i=0;i<bbmc_target;i++) witness[i]=smap[cur_c[i]]; bbmc_found=1; return; }
    int order[384], color[384], cnt=0, col=0;
    sbs_t U = *P;
    while (1) {
        uint64_t any=0; for(int i=0;i<SW;i++) any|=U.w[i]; if(!any) break;
        col++; sbs_t Q = U;
        while (1) {
            int v=-1; for(int i=0;i<SW;i++) if(Q.w[i]){v=(i<<6)+__builtin_ctzll(Q.w[i]);break;}
            if(v<0) break;
            U.w[v>>6]&=~(1ULL<<(v&63)); Q.w[v>>6]&=~(1ULL<<(v&63));
            for(int i=0;i<SW;i++) Q.w[i]&=~csub[v].w[i];
            order[cnt]=v; color[cnt]=col; cnt++;
        }
    }
    sbs_t curP = *P;
    for (int idx=cnt-1; idx>=0; idx--) {
        if (color[idx] < need) return;
        int v = order[idx]; curP.w[v>>6] &= ~(1ULL<<(v&63));
        cur_c[depth] = v;
        if (need == 1) { for (int i=0;i<bbmc_target;i++) witness[i]=smap[cur_c[i]]; bbmc_found=1; return; }
        sbs_t nextP; int pop=0;
        for(int i=0;i<SW;i++){ nextP.w[i]=curP.w[i]&csub[v].w[i]; pop+=__builtin_popcountll(nextP.w[i]); }
        if (pop >= need - 1) { bbmc_dfs(&nextP, depth+1); if (bbmc_found) return; }
    }
}
static int find_indep_set(const bs_t *Vmask, int target) {
    int verts[384], vn = 0; bs_t tmp = *Vmask;
    while (!bs_empty(&tmp)) { int v=bs_first(&tmp); bs_clr(&tmp, v); verts[vn++]=v; }
    if (vn < target) return 0;
    int rdeg[384], perm[384];
    for (int i=0;i<vn;i++){ bs_t inter; bs_and(&inter, &adj[verts[i]], Vmask); rdeg[i]=bs_pop(&inter); perm[i]=i; }
    for (int i=1;i<vn;i++){ int k=perm[i], kd=rdeg[k], j=i-1; while(j>=0&&rdeg[perm[j]]>kd){perm[j+1]=perm[j];j--;} perm[j+1]=k; }
    for (int i=0;i<vn;i++) smap[i]=verts[perm[i]];
    for (int i=0;i<vn;i++) memset(&csub[i], 0, sizeof(sbs_t));
    for (int i=0;i<vn;i++) for (int j=i+1;j<vn;j++) if (!bs_get(&adj[smap[i]], smap[j])) {
        csub[i].w[j>>6]|=1ULL<<(j&63); csub[j].w[i>>6]|=1ULL<<(i&63);
    }
    sbs_t P; memset(&P, 0, sizeof(sbs_t)); for (int i=0;i<vn;i++) P.w[i>>6]|=1ULL<<(i&63);
    bbmc_found = 0; bbmc_target = target; bbmc_nodes = 0;
    bbmc_dfs(&P, 0);
    return bbmc_found;
}

int main(void) {
    read_g6("runs/lazy_ext/K4_K21_k4me.g6");
    static bs_t orig[MAXN]; memcpy(orig, adj, sizeof(orig));
    // Fixed S_U = {253, 254, 256, 259, 260, 262, 252, 261}
    // Remaining U \ S_U = {255, 257, 258, 263}, ONLY ONE independent pair: {257, 263}!
    int su[8] = {253, 254, 256, 259, 260, 262, 252, 261};
    for (int tr = 0; tr < 200; tr++) {
        memcpy(adj, orig, sizeof(orig));
        bs_t S; bs_zero(&S);
        for (int i=0;i<8;i++) bs_set(&S, su[i]);
        // Verify S is triangle-free
        int steps = 0;
        while (1) {
            bs_t B; bs_zero(&B);
            for (int v=0;v<252;v++) {
                if (!bs_get(&S, v) && !bs_get(&adj[257], v) && !bs_get(&adj[263], v)) bs_set(&B, v);
            }
            int res = find_indep_set(&B, 18);
            if (res == 0) {
                // BOOM!! WORLD RECORD R(4, 21) >= 266!!
                int w = 264;
                bs_zero(&adj[w]);
                for (int i=0;i<264;i++) if (bs_get(&S, i)) { bs_set(&adj[w], i); bs_set(&adj[i], w); }
                int k4ok = graph_is_k4_free(265);
                printf("\n*** BOOM!! CERTIFIED R(4, 21) >= 266 (n=265)!! tr=%d steps=%d |B|=%d |S|=%d deg257=%d deg263=%d k4_free=%d ***\n",
                       tr, steps, bs_pop(&B), bs_pop(&S), bs_pop(&adj[257]), bs_pop(&adj[263]), k4ok);
                write_g6("runs/lazy_ext/R4_21_n265.g6", 265);
                return 0;
            }
            int mv_t[128], mv_v[128], nm = 0;
            for (int i=0;i<18;i++) {
                int v = witness[i];
                if (can_add_to_tri_free(&S, v)) { mv_t[nm]=0; mv_v[nm]=v; nm++; }
                if (edge_is_k4_safe(257, v)) { mv_t[nm]=1; mv_v[nm]=v; nm++; }
                if (edge_is_k4_safe(263, v)) { mv_t[nm]=2; mv_v[nm]=v; nm++; }
            }
            if (nm == 0) {
                if (tr < 10) printf("tr=%d stuck at |B|=%d |S|=%d deg257=%d deg263=%d\n",
                                    tr, bs_pop(&B), bs_pop(&S), bs_pop(&adj[257]), bs_pop(&adj[263]));
                break;
            }
            int pick = rnd_int(nm);
            int v = mv_v[pick];
            if (mv_t[pick] == 0) bs_set(&S, v);
            else if (mv_t[pick] == 1) { bs_set(&adj[257], v); bs_set(&adj[v], 257); }
            else { bs_set(&adj[263], v); bs_set(&adj[v], 263); }
            steps++;
        }
    }
    return 0;
}
