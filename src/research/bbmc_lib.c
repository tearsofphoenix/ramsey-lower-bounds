#include <stdint.h>
#include <string.h>

#define SW 6
typedef struct { uint64_t w[SW]; } sbs_t;
static sbs_t csub[384];
static int smap[384], cur_c[64], g_wit[64];
static int g_found, g_target;
static uint64_t g_nodes, g_lim;

static void dfs(const sbs_t *P, int depth) {
    if (g_found) return;
    if (g_lim && ++g_nodes > g_lim) { g_found = -1; return; }
    int need = g_target - depth;
    if (need <= 0) { for (int i=0;i<g_target;i++) g_wit[i]=smap[cur_c[i]]; g_found=1; return; }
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
        if (need == 1) { for (int i=0;i<g_target;i++) g_wit[i]=smap[cur_c[i]]; g_found=1; return; }
        sbs_t nextP; int pop=0;
        for(int i=0;i<SW;i++){ nextP.w[i]=curP.w[i]&csub[v].w[i]; pop+=__builtin_popcountll(nextP.w[i]); }
        if (pop >= need - 1) { dfs(&nextP, depth+1); if (g_found) return; }
    }
}

// adj_flat: n*n uint8_t adjacency matrix (1 = red edge)
// verts: list of vn vertices to check
// out_wit: int[target]
int find_indep_c(int n, const uint8_t *adj_flat, int vn, const int *verts, int target, uint64_t lim, int *out_wit) {
    if (vn < target) return 0;
    int rdeg[384], perm[384];
    for (int i=0;i<vn;i++) {
        int u = verts[i], d = 0;
        for (int j=0;j<vn;j++) if (adj_flat[u*n + verts[j]]) d++;
        rdeg[i] = d; perm[i] = i;
    }
    for (int i=1;i<vn;i++) {
        int k=perm[i], kd=rdeg[k], j=i-1;
        while(j>=0 && rdeg[perm[j]]>kd){perm[j+1]=perm[j];j--;}
        perm[j+1]=k;
    }
    for (int i=0;i<vn;i++) smap[i] = verts[perm[i]];
    for (int i=0;i<vn;i++) memset(&csub[i], 0, sizeof(sbs_t));
    for (int i=0;i<vn;i++) for (int j=i+1;j<vn;j++) {
        if (!adj_flat[smap[i]*n + smap[j]]) {
            csub[i].w[j>>6] |= 1ULL<<(j&63);
            csub[j].w[i>>6] |= 1ULL<<(i&63);
        }
    }
    sbs_t P; memset(&P, 0, sizeof(sbs_t));
    for (int i=0;i<vn;i++) P.w[i>>6] |= 1ULL<<(i&63);
    g_found = 0; g_target = target; g_nodes = 0; g_lim = lim;
    dfs(&P, 0);
    if (g_found == 1 && out_wit) {
        for (int i=0;i<target;i++) out_wit[i] = g_wit[i];
    }
    return g_found;
}
