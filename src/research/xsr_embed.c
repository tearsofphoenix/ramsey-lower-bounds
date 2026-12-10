#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXNG 1280
#define NWG 20
#define MAXNH 64

typedef struct { uint64_t w[NWG]; } gbs_t;
static inline void gbs_zero(gbs_t *a) { memset(a, 0, sizeof(gbs_t)); }
static inline void gbs_set(gbs_t *a, int i) { a->w[i >> 6] |= (1ULL << (i & 63)); }
static inline void gbs_clr(gbs_t *a, int i) { a->w[i >> 6] &= ~(1ULL << (i & 63)); }
static inline int  gbs_get(const gbs_t *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline int  gbs_pop(const gbs_t *a) {
    int c = 0;
    for (int i = 0; i < NWG; i++) c += __builtin_popcountll(a->w[i]);
    return c;
}
static inline int gbs_empty(const gbs_t *a) {
    uint64_t x = 0;
    for (int i = 0; i < NWG; i++) x |= a->w[i];
    return x == 0;
}
static inline int gbs_nth(const gbs_t *a, int k) {
    for (int i = 0; i < NWG; i++) {
        int c = __builtin_popcountll(a->w[i]);
        if (k < c) {
            uint64_t x = a->w[i];
            while (k--) x &= x - 1;
            return (i << 6) + __builtin_ctzll(x);
        }
        k -= c;
    }
    return -1;
}

static int NG, NH, KFORB; // M must have no K_{KFORB} (i.e. K_{k-1}-free!)
static gbs_t adjG[MAXNG], nonG[MAXNG], allG;
static uint64_t adjH[MAXNH];

static int read_g6_G(const char *path) {
    if (strncmp(path, "paley:", 6) == 0) {
        int p = atoi(path + 6);
        NG = p;
        gbs_zero(&allG);
        for (int i = 0; i < p; i++) { gbs_zero(&adjG[i]); gbs_set(&allG, i); }
        int is_qr[MAXNG]; memset(is_qr, 0, sizeof(is_qr));
        for (int x = 1; x < p; x++) is_qr[(x * x) % p] = 1;
        for (int i = 0; i < p; i++) for (int j = 0; j < p; j++) if (i != j && is_qr[(j - i + p) % p]) gbs_set(&adjG[i], j);
        for (int i = 0; i < p; i++) {
            for (int w = 0; w < NWG; w++) nonG[i].w[w] = allG.w[w] & ~adjG[i].w[w];
            gbs_clr(&nonG[i], i);
        }
        return p;
    }
    FILE *f = fopen(path, "r"); if (!f) { perror(path); return -1; }
    static char buf[1048576]; if (!fgets(buf, sizeof(buf), f)) { fclose(f); return -1; }
    fclose(f);
    char *p = buf;
    if (strncmp(p, ">>graph6<<", 10) == 0) p += 10;
    int n;
    if (*p != 126) n = *p++ - 63;
    else { p++; n = ((p[0]-63)<<12) | ((p[1]-63)<<6) | (p[2]-63); p += 3; }
    NG = n;
    gbs_zero(&allG);
    for (int i = 0; i < n; i++) { gbs_zero(&adjG[i]); gbs_set(&allG, i); }
    int bit = 0, val = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        if (!bit) { val = *p++ - 63; bit = 6; }
        bit--;
        if ((val >> bit) & 1) { gbs_set(&adjG[i], j); gbs_set(&adjG[j], i); }
    }
    for (int i = 0; i < n; i++) {
        for (int w = 0; w < NWG; w++) nonG[i].w[w] = allG.w[w] & ~adjG[i].w[w];
        gbs_clr(&nonG[i], i);
    }
    return n;
}

static int read_g6_H(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) { perror(path); return -1; }
    static char buf[65536]; if (!fgets(buf, sizeof(buf), f)) { fclose(f); return -1; }
    fclose(f);
    char *p = buf;
    if (strncmp(p, ">>graph6<<", 10) == 0) p += 10;
    int n;
    if (*p != 126) n = *p++ - 63;
    else { p++; n = ((p[0]-63)<<12) | ((p[1]-63)<<6) | (p[2]-63); p += 3; }
    NH = n;
    memset(adjH, 0, sizeof(adjH));
    int bit = 0, val = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        if (!bit) { val = *p++ - 63; bit = 6; }
        bit--;
        if ((val >> bit) & 1) { adjH[i] |= (1ULL << j); adjH[j] |= (1ULL << i); }
    }
    return n;
}

// Check if bitmask P in H contains a clique of size need
static int h_has_clique(uint64_t P, int need) {
    if (need <= 0) return 1;
    if (__builtin_popcountll(P) < need) return 0;
    if (need == 1) return P != 0;
    if (need == 2) {
        uint64_t t = P;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            if (adjH[v] & P) return 1;
        }
        return 0;
    }
    while (__builtin_popcountll(P) >= need) {
        int v = __builtin_ctzll(P); P &= P - 1;
        if (h_has_clique(P & adjH[v], need - 1)) return 1;
    }
    return 0;
}

static inline int can_add_H_kfree(uint64_t maskH, int u) {
    return !h_has_clique(maskH & adjH[u], KFORB - 1);
}

static uint64_t rng_s[2] = { 0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL };
static inline uint64_t xorshift(void) {
    uint64_t x = rng_s[0], y = rng_s[1];
    rng_s[0] = y; x ^= x << 23; rng_s[1] = x ^ y ^ (x >> 17) ^ (y >> 26);
    return rng_s[1] + y;
}
static inline int rnd_int(int n) { return (int)(xorshift() % (uint64_t)n); }

typedef struct {
    int sz;
    int h[MAXNH];
    int g[MAXNH];
    uint64_t maskH;
} emb_t;

#define POOL_SZ 64
static emb_t pool[POOL_SZ];
static int pool_n = 0;
static int best_sz = 0;
static emb_t best_emb;
static const char *g_out_path = NULL;

static int verify_emb(const emb_t *e) {
    uint64_t mh = 0;
    for (int i = 0; i < e->sz; i++) {
        mh |= (1ULL << e->h[i]);
        for (int j = i + 1; j < e->sz; j++) {
            if (e->h[i] == e->h[j] || e->g[i] == e->g[j]) return 0;
            int eh = (int)((adjH[e->h[i]] >> e->h[j]) & 1ULL);
            int eg = gbs_get(&adjG[e->g[i]], e->g[j]);
            if (eh != eg) return 0;
        }
    }
    if (h_has_clique(mh, KFORB)) return 0;
    return 1;
}

static void record_emb(const emb_t *e) {
    if (e->sz > best_sz) {
        if (!verify_emb(e)) { fprintf(stderr, "BUG: invalid emb!\n"); exit(2); }
        best_sz = e->sz;
        best_emb = *e;
        printf("\n*** NEW BEST |M| = %d (n = %d + %d + %d = %d, bound >= %d)!! ***\n",
               best_sz, NG, NH, best_sz, NG + NH + best_sz, NG + NH + best_sz + 1);
        printf("  embH: [");
        for (int i = 0; i < best_sz; i++) printf("%s%d", i?", ":"", best_emb.h[i]);
        printf("]\n  embG: [");
        for (int i = 0; i < best_sz; i++) printf("%s%d", i?", ":"", best_emb.g[i]);
        printf("]\n");
        fflush(stdout);
        if (g_out_path) {
            FILE *f = fopen(g_out_path, "w");
            if (f) {
                fprintf(f, "sz=%d\nembH=", best_sz);
                for (int i = 0; i < best_sz; i++) fprintf(f, "%s%d", i?",":"", best_emb.h[i]);
                fprintf(f, "\nembG=");
                for (int i = 0; i < best_sz; i++) fprintf(f, "%s%d", i?",":"", best_emb.g[i]);
                fprintf(f, "\n");
                fclose(f);
            }
        }
    }
    // Insert into pool (keep diverse top embeddings)
    if (pool_n < POOL_SZ) {
        pool[pool_n++] = *e;
    } else {
        int worst_i = 0;
        for (int i = 1; i < POOL_SZ; i++) {
            if (pool[i].sz < pool[worst_i].sz) worst_i = i;
        }
        if (e->sz >= pool[worst_i].sz) {
            // Avoid exact duplicate maskH if possible
            for (int i = 0; i < POOL_SZ; i++) {
                if (pool[i].maskH == e->maskH && pool[i].sz == e->sz) {
                    if (rnd_int(4) == 0) pool[i] = *e;
                    return;
                }
            }
            pool[worst_i] = *e;
        }
    }
}

// Recompute exact candidate bitsets for all unmapped u in H given partial emb
static void build_cands(const emb_t *e, gbs_t cand[MAXNH], uint64_t *availH_out) {
    uint64_t availH = 0;
    gbs_t usedG; gbs_zero(&usedG);
    for (int i = 0; i < e->sz; i++) gbs_set(&usedG, e->g[i]);
    for (int u = 0; u < NH; u++) {
        if ((e->maskH >> u) & 1ULL) continue;
        if (!can_add_H_kfree(e->maskH, u)) continue;
        gbs_t c = allG;
        for (int w = 0; w < NWG; w++) c.w[w] &= ~usedG.w[w];
        for (int i = 0; i < e->sz; i++) {
            const gbs_t *m = ((adjH[u] >> e->h[i]) & 1ULL) ? &adjG[e->g[i]] : &nonG[e->g[i]];
            for (int w = 0; w < NWG; w++) c.w[w] &= m->w[w];
        }
        if (!gbs_empty(&c)) {
            cand[u] = c;
            availH |= (1ULL << u);
        }
    }
    *availH_out = availH;
}

// Bounded DFS completion from a partial embedding!
static uint64_t dfs_nodes, dfs_lim;
static int dfs_target;
static emb_t cur_e;

static void dfs_extend(const gbs_t cand[MAXNH], uint64_t availH) {
    if (cur_e.sz > best_sz) record_emb(&cur_e);
    if (++dfs_nodes > dfs_lim) return;
    int avail_cnt = __builtin_popcountll(availH);
    if (cur_e.sz + avail_cnt <= dfs_target) return;

    // Pick vertex u in availH!
    // Heuristic: pick u with SMALLEST positive cand count if we want exact refutation,
    // OR pick u with LARGEST cand count? Actually for finding maximum independent extension,
    // ordering by smallest cand count with tie-breaking or trying a few branching choices!
    // WAIT: since we can SKIP vertices of availH (M is a SUBSET of H!), at each step we branch:
    // choose u in availH (e.g., max cand count or random high cand count), try mapping u -> v for v in cand[u],
    // AND ALSO branch on skipping u!
    // Better: pick u with HIGHEST popcount(cand[u]) first when searching for big extensions!
    int best_u = -1, best_p = -1;
    uint64_t t = availH;
    int u_list[MAXNH], p_list[MAXNH], nu = 0;
    while (t) {
        int u = __builtin_ctzll(t); t &= t - 1;
        int p = gbs_pop(&cand[u]);
        u_list[nu] = u; p_list[nu] = p; nu++;
        if (p > best_p) { best_p = p; best_u = u; }
    }
    if (best_u < 0) return;

    // If total cand counts across availH are small, do exact branching over best_u (map or skip)
    // Try up to K_branch values of v in cand[best_u] (randomly sampled if best_p > 8)
    int u = best_u;
    int max_try = (best_p <= 6) ? best_p : 6;
    int tried[16], nt = 0;
    for (int k = 0; k < max_try; k++) {
        int v;
        if (best_p <= 6) v = gbs_nth(&cand[u], k);
        else {
            v = gbs_nth(&cand[u], rnd_int(best_p));
            int dup = 0; for (int j = 0; j < nt; j++) if (tried[j] == v) { dup = 1; break; }
            if (dup) continue;
        }
        tried[nt++] = v;

        // Map u -> v
        gbs_t ncand[MAXNH];
        uint64_t navail = 0;
        uint64_t nmaskH = cur_e.maskH | (1ULL << u);
        uint64_t rem = availH & ~(1ULL << u);
        while (rem) {
            int w = __builtin_ctzll(rem); rem &= rem - 1;
            if (!can_add_H_kfree(nmaskH, w)) continue;
            const gbs_t *m = ((adjH[w] >> u) & 1ULL) ? &adjG[v] : &nonG[v];
            uint64_t any = 0;
            for (int iw = 0; iw < NWG; iw++) {
                uint64_t val = cand[w].w[iw] & m->w[iw];
                ncand[w].w[iw] = val;
                any |= val;
            }
            if (any) navail |= (1ULL << w);
        }
        cur_e.h[cur_e.sz] = u;
        cur_e.g[cur_e.sz] = v;
        cur_e.maskH = nmaskH;
        cur_e.sz++;
        dfs_extend(ncand, navail);
        cur_e.sz--;
        cur_e.maskH &= ~(1ULL << u);
        if (dfs_nodes > dfs_lim) return;
    }

    // Branch: skip u!
    if (cur_e.sz + avail_cnt - 1 > dfs_target) {
        dfs_extend(cand, availH & ~(1ULL << u));
    }
}

// Fast greedy lookahead roll-out from a partial embedding
static void greedy_extend(emb_t *e, int lookahead) {
    gbs_t cand[MAXNH];
    uint64_t availH;
    build_cands(e, cand, &availH);
    while (availH) {
        int u_list[MAXNH], p_list[MAXNH], nu = 0;
        uint64_t t = availH;
        while (t) {
            int u = __builtin_ctzll(t); t &= t - 1;
            u_list[nu] = u; p_list[nu] = gbs_pop(&cand[u]); nu++;
        }
        int best_u = -1, best_v = -1, best_sc = -1;
        int n_samples = lookahead ? 24 : 1;
        for (int s = 0; s < n_samples; s++) {
            int idx = rnd_int(nu);
            int u = u_list[idx];
            int v = gbs_nth(&cand[u], rnd_int(p_list[idx]));
            if (!lookahead) { best_u = u; best_v = v; break; }
            // Score (u, v) by how many remaining w still have >= 1 candidate!
            int alive = 0;
            uint64_t nmaskH = e->maskH | (1ULL << u);
            for (int j = 0; j < nu; j++) {
                int w = u_list[j];
                if (w == u) continue;
                const gbs_t *m = ((adjH[w] >> u) & 1ULL) ? &adjG[v] : &nonG[v];
                int has = 0;
                for (int iw = 0; iw < NWG; iw++) if (cand[w].w[iw] & m->w[iw]) { has = 1; break; }
                if (has) alive++;
            }
            if (alive > best_sc || (alive == best_sc && rnd_int(2) == 0)) {
                best_sc = alive; best_u = u; best_v = v;
            }
        }
        if (best_u < 0) break;
        // Apply best_u -> best_v
        e->h[e->sz] = best_u;
        e->g[e->sz] = best_v;
        e->maskH |= (1ULL << best_u);
        e->sz++;
        uint64_t navail = 0;
        for (int j = 0; j < nu; j++) {
            int w = u_list[j];
            if (w == best_u) continue;
            if (!can_add_H_kfree(e->maskH, w)) continue;
            const gbs_t *m = ((adjH[w] >> best_u) & 1ULL) ? &adjG[best_v] : &nonG[best_v];
            uint64_t any = 0;
            for (int iw = 0; iw < NWG; iw++) {
                cand[w].w[iw] &= m->w[iw];
                any |= cand[w].w[iw];
            }
            if (any) navail |= (1ULL << w);
        }
        availH = navail;
    }
    record_emb(e);
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <G.g6|paley:p> <H.g6> <k_forb> <seconds> <out.txt> [seed] [init_embH] [init_embG]\n", argv[0]);
        return 1;
    }
    if (read_g6_G(argv[1]) < 0) return 1;
    if (read_g6_H(argv[2]) < 0) return 1;
    KFORB = atoi(argv[3]);
    int secs = atoi(argv[4]);
    g_out_path = argv[5];
    uint64_t seed = (argc > 6) ? (uint64_t)atoll(argv[6]) : (uint64_t)time(NULL);
    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= (seed + 7) * 0xbf58476d1ce4e5b9ULL;
    for (int i = 0; i < 20; i++) xorshift();

    printf("xsr_embed: NG=%d, NH=%d, K_forb=%d (no K_%d in M), secs=%d, seed=%llu\n",
           NG, NH, KFORB, KFORB, secs, (unsigned long long)seed);
    fflush(stdout);

    // Optional warm start from comma-separated embH and embG
    if (argc > 8) {
        emb_t init; memset(&init, 0, sizeof(init));
        char *sh = strdup(argv[7]), *sg = strdup(argv[8]);
        char *th = strtok(sh, ","), *tg = strtok(sg, ",");
        while (th && tg) {
            int hh = atoi(th), gg = atoi(tg);
            init.h[init.sz] = hh; init.g[init.sz] = gg;
            init.maskH |= (1ULL << hh);
            init.sz++;
            th = strtok(NULL, ","); tg = strtok(NULL, ",");
        }
        free(sh); free(sg);
        printf("Warm-starting with |M|=%d (valid=%d)\n", init.sz, verify_emb(&init));
        if (verify_emb(&init)) {
            record_emb(&init);
            for (int i = 0; i < 8; i++) pool[pool_n++] = init;
        }
    }

    time_t t_start = time(NULL);
    uint64_t iters = 0;

    // Initial cold starts
    for (int i = 0; i < 200; i++) {
        emb_t e; memset(&e, 0, sizeof(e));
        greedy_extend(&e, 1);
    }

    while (time(NULL) - t_start < secs) {
        iters++;
        if (iters % 10 == 0) {
            // Cold start with lookahead
            emb_t e; memset(&e, 0, sizeof(e));
            greedy_extend(&e, 1);
        } else {
            // Destroy-and-repair from pool (50% best_emb, 50% random pool)
            emb_t base = (rnd_int(2) == 0 && best_sz > 0) ? best_emb : pool[rnd_int(pool_n)];
            if (base.sz <= 3) continue;
            // Keep k vertices (destroy d = 2..min(7, sz-2))
            int max_d = base.sz - 2;
            if (max_d > 7) max_d = 7;
            int d = 2 + rnd_int(max_d - 1);
            int keep = base.sz - d;
            // Random subset of size keep
            int perm[MAXNH];
            for (int i = 0; i < base.sz; i++) perm[i] = i;
            for (int i = base.sz - 1; i > 0; i--) { int j = rnd_int(i + 1); int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
            emb_t part; memset(&part, 0, sizeof(part));
            for (int i = 0; i < keep; i++) {
                int idx = perm[i];
                part.h[part.sz] = base.h[idx];
                part.g[part.sz] = base.g[idx];
                part.maskH |= (1ULL << base.h[idx]);
                part.sz++;
            }

            if (iters % 3 == 0) {
                // Exact/bounded DFS repair!!
                gbs_t cand[MAXNH]; uint64_t availH;
                build_cands(&part, cand, &availH);
                if (part.sz + __builtin_popcountll(availH) > best_sz - 1) {
                    cur_e = part;
                    dfs_nodes = 0;
                    dfs_lim = 4000;
                    dfs_target = best_sz - 1;
                    dfs_extend(cand, availH);
                }
            } else {
                // Lookahead greedy repair
                greedy_extend(&part, 1);
            }
        }
        if (iters % 2000 == 0) {
            printf("[%lds] iters=%llu best_sz=%d (bound >= %d)\n",
                   (long)(time(NULL) - t_start), (unsigned long long)iters,
                   best_sz, NG + NH + best_sz + 1);
            fflush(stdout);
        }
    }
    printf("Finished after %llu iters. FINAL best |M| = %d (n=%d, bound >= %d)\n",
           (unsigned long long)iters, best_sz, NG + NH + best_sz, NG + NH + best_sz + 1);
    return 0;
}
