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
    FILE *f = fopen(path, "r"); if (!f) { perror(path); return -1; }
    static char buf[262144]; if (!fgets(buf, sizeof(buf), f)) { fclose(f); return -1; }
    fclose(f);
    char *p = buf;
    if (strncmp(p, ">>graph6<<", 10) == 0) p += 10;
    int n;
    if (*p != 126) { n = *p++ - 63; }
    else { p++; n = ((p[0]-63)<<12) | ((p[1]-63)<<6) | (p[2]-63); p += 3; }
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
    FILE *f = fopen(path, "w"); if (!f) { perror(path); return; }
    if (n <= 62) fputc(n + 63, f);
    else { fputc(126, f); fputc(((n>>12)&63)+63, f); fputc(((n>>6)&63)+63, f); fputc((n&63)+63, f); }
    int bit=5, cur=0;
    for (int j=1;j<n;j++) for (int i=0;i<j;i++) {
        if (bs_get(&adj[i], j)) cur |= (1 << bit);
        if (bit == 0) { fputc(cur + 63, f); bit = 5; cur = 0; }
        else bit--;
    }
    if (bit != 5) fputc(cur + 63, f);
    fputc('\n', f);
    fclose(f);
}

static int edge_is_k4_safe(int u, int v) {
    if (u == v || bs_get(&adj[u], v)) return 0;
    bs_t cn; bs_and(&cn, &adj[u], &adj[v]);
    bs_t tmp = cn;
    while (!bs_empty(&tmp)) { int x = bs_first(&tmp); bs_clr(&tmp, x); if (!bs_disjoint(&adj[x], &cn)) return 0; }
    return 1;
}

static int graph_is_k4_free(int n) {
    for (int u=0; u<n; u++) {
        bs_t nu = adj[u];
        while (!bs_empty(&nu)) {
            int v = bs_first(&nu); bs_clr(&nu, v);
            if (v <= u) continue;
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
static int smap[384];
static int bbmc_found, bbmc_target;
static uint64_t bbmc_nodes, bbmc_lim;
static int cur_clique[64], witness[64];

static void bbmc_dfs(const sbs_t *P, int depth) {
    if (bbmc_found) return;
    if (bbmc_lim && ++bbmc_nodes > bbmc_lim) { bbmc_found = -1; return; }
    int need = bbmc_target - depth;
    if (need <= 0) {
        for (int i=0;i<bbmc_target;i++) witness[i] = smap[cur_clique[i]];
        bbmc_found = 1;
        return;
    }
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
        cur_clique[depth] = v;
        if (need == 1) {
            for (int i=0;i<bbmc_target;i++) witness[i] = smap[cur_clique[i]];
            bbmc_found = 1;
            return;
        }
        sbs_t nextP; int pop = 0;
        for (int i=0;i<SW;i++) { nextP.w[i] = curP.w[i] & csub[v].w[i]; pop += __builtin_popcountll(nextP.w[i]); }
        if (pop >= need - 1) { bbmc_dfs(&nextP, depth+1); if (bbmc_found) return; }
    }
}

// Returns 1 if found witness (stored in witness[0..target-1]), 0 if NONE, -1 if timeout
static int find_indep_set(const bs_t *Vmask, int target, uint64_t lim) {
    int verts[384], vn = 0;
    bs_t tmp = *Vmask;
    while (!bs_empty(&tmp)) { int v = bs_first(&tmp); bs_clr(&tmp, v); verts[vn++] = v; }
    if (vn < target) return 0;
    if (target <= 0) return 1;
    int rdeg[384], perm[384];
    for (int i=0;i<vn;i++) { bs_t inter; bs_and(&inter, &adj[verts[i]], Vmask); rdeg[i]=bs_pop(&inter); perm[i]=i; }
    for (int i=1;i<vn;i++) { int k=perm[i], kd=rdeg[k], j=i-1; while(j>=0 && rdeg[perm[j]]>kd){perm[j+1]=perm[j];j--;} perm[j+1]=k; }
    for (int i=0;i<vn;i++) smap[i] = verts[perm[i]];
    for (int i=0;i<vn;i++) memset(&csub[i], 0, sizeof(sbs_t));
    for (int i=0;i<vn;i++) for (int j=i+1;j<vn;j++) if (!bs_get(&adj[smap[i]], smap[j])) {
        csub[i].w[j>>6] |= 1ULL<<(j&63); csub[j].w[i>>6] |= 1ULL<<(i&63);
    }
    sbs_t P; memset(&P, 0, sizeof(sbs_t)); for (int i=0;i<vn;i++) P.w[i>>6] |= 1ULL<<(i&63);
    bbmc_found = 0; bbmc_target = target; bbmc_nodes = 0; bbmc_lim = lim;
    bbmc_dfs(&P, 0);
    return bbmc_found;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <g6> <t> <base_n> <base_alpha> <out_prefix> [trials] [seed]\n", argv[0]);
        return 1;
    }
    const char *g6 = argv[1];
    int t = atoi(argv[2]);
    int base_n = atoi(argv[3]);
    int base_alpha = atoi(argv[4]);
    const char *out_prefix = argv[5];
    int trials = (argc > 6) ? atoi(argv[6]) : 300;
    uint64_t seed = (argc > 7) ? (uint64_t)atoll(argv[7]) : (uint64_t)time(NULL);
    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= (seed + 1) * 0xbf58476d1ce4e5b9ULL;
    for (int i=0;i<10;i++) xorshift();

    if (read_g6(g6) < 0) return 1;
    static bs_t orig_adj[MAXN];
    int orig_N = N;
    memcpy(orig_adj, adj, sizeof(orig_adj));
    printf("Loaded %s: N=%d, t=%d, base_n=%d (base_alpha=%d)\n", g6, N, t, base_n, base_alpha);

    int best_N = orig_N;
    int best_min_sub = 9999;

    for (int tr = 0; tr < trials; tr++) {
        N = orig_N;
        memcpy(adj, orig_adj, sizeof(orig_adj));

        bs_t S; bs_zero(&S);
        // Seed S with maximal triangle-free subset of U = [base_n..N-1], prioritizing higher-degree (clones) first
        int un = N - base_n;
        int uord[64];
        for (int i=0;i<un;i++) uord[i] = base_n + i;
        // Sort high-degree first, randomize ties & sometimes fully shuffle
        if (tr % 5 != 4) {
            for (int i=0;i<un;i++) for (int j=i+1;j<un;j++) {
                int di = bs_pop(&adj[uord[i]]), dj = bs_pop(&adj[uord[j]]);
                if (dj > di || (dj == di && rnd_int(2))) { int tmp=uord[i]; uord[i]=uord[j]; uord[j]=tmp; }
            }
        } else {
            for (int i=un-1;i>0;i--) { int j=rnd_int(i+1); int tmp=uord[i]; uord[i]=uord[j]; uord[j]=tmp; }
        }
        for (int i=0;i<un;i++) if (can_add_to_tri_free(&S, uord[i])) bs_set(&S, uord[i]);

        // Collect remaining U \ S
        int ru[32], run = 0;
        for (int u=base_n; u<N; u++) if (!bs_get(&S, u)) ru[run++] = u;

        // Precompute independent sets of ru (edges inside ru won't change during base saturation)
        uint32_t ru_adj[32];
        for (int i=0;i<run;i++) {
            ru_adj[i] = 0;
            for (int j=0;j<run;j++) if (i!=j && bs_get(&adj[ru[i]], ru[j])) ru_adj[i] |= (1u<<j);
        }
        uint32_t isets[4096]; int n_isets = 0;
        uint32_t sm[32]; int sp_pos[32], sp = 0;
        sm[0] = 0; sp_pos[0] = 0; sp = 1;
        while (sp > 0) {
            sp--;
            uint32_t m = sm[sp]; int pos = sp_pos[sp];
            if (pos == run) { if (n_isets < 4096) isets[n_isets++] = m; continue; }
            sm[sp] = m; sp_pos[sp] = pos + 1; sp++;
            if ((ru_adj[pos] & m) == 0) { sm[sp] = m | (1u<<pos); sp_pos[sp] = pos + 1; sp++; }
        }

        // Lazy hitting-set loop!
        int steps = 0, stuck = 0, success = 0;
        int pS_pct = (tr % 4 == 0) ? 70 : (tr % 4 == 1) ? 50 : (tr % 4 == 2) ? 30 : 90;
        while (steps < 400) {
            bs_t Rbase; bs_zero(&Rbase);
            for (int v=0;v<base_n;v++) if (!bs_get(&S, v)) bs_set(&Rbase, v);

            int all_ok = 1;
            int fail_need = 0;
            uint32_t fail_mask = 0;
            int fail_sub_sz = 0;

            // Check largest k first
            for (int k = run; k >= 0 && all_ok; k--) {
                int need = (t - 1) - k;
                if (need > base_alpha) continue;
                for (int ii = 0; ii < n_isets; ii++) {
                    uint32_t m = isets[ii];
                    if (__builtin_popcount(m) != k) continue;
                    bs_t sub = Rbase;
                    for (int j=0;j<run;j++) if ((m>>j)&1) bs_andnot(&sub, &sub, &adj[ru[j]]);
                    int ssz = bs_pop(&sub);
                    if (ssz < need) continue;
                    int res = find_indep_set(&sub, need, 3000000ULL);
                    if (res == 1) {
                        all_ok = 0;
                        fail_need = need;
                        fail_mask = m;
                        fail_sub_sz = ssz;
                        break;
                    } else if (res == -1) {
                        // Timed out — treat as stuck for this trial
                        all_ok = 0;
                        if (tr < 5) printf("  TIMEOUT tr=%d steps=%d |S|=%d k=%d need=%d ssz=%d\n", tr, steps, bs_pop(&S), k, need, ssz); stuck = 1; break;
                    }
                }
            }

            if (all_ok) {
                success = 1;
                break;
            }
            if (stuck) break;
            if (fail_sub_sz < best_min_sub) best_min_sub = fail_sub_sz;

            // Collect legal moves to kill witness[0..fail_need-1]!
            int s_moves[64], ns = 0;
            int e_u[512], e_v[512], ne = 0;
            for (int i = 0; i < fail_need; i++) {
                int v = witness[i];
                if (can_add_to_tri_free(&S, v)) s_moves[ns++] = v;
                for (int j = 0; j < run; j++) {
                    if ((fail_mask >> j) & 1) {
                        int u = ru[j];
                        if (edge_is_k4_safe(u, v)) { e_u[ne] = u; e_v[ne] = v; ne++; }
                    }
                }
            }

            if (ns == 0 && ne == 0) { if (tr < 5) printf("  STUCK tr=%d steps=%d |S|=%d fail_need=%d fail_sub=%d run=%d mask=%u\n", tr, steps, bs_pop(&S), fail_need, fail_sub_sz, run, fail_mask);
                stuck = 1;
                break;
            }

            // Choose move
            if (ns > 0 && (ne == 0 || rnd_int(100) < pS_pct)) {
                int v = s_moves[rnd_int(ns)];
                bs_set(&S, v);
            } else {
                int idx = rnd_int(ne);
                int u = e_u[idx], v = e_v[idx];
                bs_set(&adj[u], v);
                bs_set(&adj[v], u);
            }
            steps++;
        }

        if (success) {
            int w = N++;
            bs_zero(&adj[w]);
            for (int i=0;i<w;i++) if (bs_get(&S, i)) { bs_set(&adj[w], i); bs_set(&adj[i], w); }
            int k4ok = graph_is_k4_free(N);
            printf("\n*** WORLD RECORD BREAKTHROUGH! tr=%d steps=%d N=%d (R(4,%d) >= %d) |S|=%d k4_free=%d ***\n",
                   tr, steps, N, t, N + 1, bs_pop(&S), k4ok);
            printf("U degrees:");
            for (int u=base_n; u<N; u++) printf(" %d:%d", u, bs_pop(&adj[u]));
            printf("\n");
            fflush(stdout);
            if (!k4ok) { fprintf(stderr, "BUG: K4 created!\n"); exit(2); }
            char fname[512];
            snprintf(fname, sizeof(fname), "%s_n%d.g6", out_prefix, N);
            write_g6(fname, N);
            if (N > best_N) {
                best_N = N;
                memcpy(orig_adj, adj, sizeof(orig_adj));
                orig_N = N;
                best_min_sub = 9999;
                printf("--> Updated base to N=%d! Continuing to push to N=%d+...\n", best_N, best_N + 1);
                fflush(stdout);
            }
        }
        if ((tr + 1) % 25 == 0) {
            printf("[tr %d/%d] best_N=%d, best_min_sub=%d\n", tr + 1, trials, best_N, best_min_sub);
            fflush(stdout);
        }
    }
    printf("Finished. Best N=%d (R(4,%d) >= %d)\n", best_N, t, best_N + 1);
    return 0;
}
