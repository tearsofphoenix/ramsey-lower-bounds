// thin.c — Fast BBMC Vertex-Thinning Tool for Reverse Thin-and-Heal Ramsey Search
// Takes an R(s, t+1) witness G on n0 vertices (0 red K_s), iteratively deletes the vertex
// appearing in the most blue K_t cliques (sampled up to CAP cliques per step) until n == target_n
// or B == 0, saving the induced subgraph as graph6.
// Compile: cc -O3 -Wall -o thin thin.c

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define W 8
#define MAXN (64 * W)
typedef uint64_t u64;
typedef struct { u64 w[W]; } bs;

static int n, NW, T_sz;
static bs B[MAXN];   // blue adjacency
static bs R[MAXN];   // red adjacency
static bs alive;
static int vhit[MAXN];
static int stk[64];
static long found_cl, cap_cl;

static u64 rs = 123456789123456789ULL;
static inline u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static inline void bs_clear(bs *a) { memset(a, 0, sizeof *a); }
static inline void bs_set(bs *a, int i) { a->w[i >> 6] |= 1ULL << (i & 63); }
static inline void bs_clr(bs *a, int i) { a->w[i >> 6] &= ~(1ULL << (i & 63)); }
static inline int bs_get(const bs *a, int i) { return (int)((a->w[i >> 6] >> (i & 63)) & 1ULL); }
static inline int bs_pop(const bs *a) {
    int c = 0; for (int k = 0; k < NW; k++) c += __builtin_popcountll(a->w[k]); return c;
}
static inline void bs_and(bs *r, const bs *a, const bs *b) {
    for (int k = 0; k < NW; k++) r->w[k] = a->w[k] & b->w[k];
}
static inline int bs_empty(const bs *a) {
    u64 x = 0; for (int k = 0; k < NW; k++) x |= a->w[k]; return x == 0;
}
static inline int bs_first(const bs *a) {
    for (int k = 0; k < NW; k++) if (a->w[k]) return (k << 6) + __builtin_ctzll(a->w[k]);
    return -1;
}
static inline int bs_next(const bs *a, int from) {
    int k = from >> 6; if (k >= NW) return -1;
    u64 m = a->w[k] & (~0ULL << (from & 63));
    for (;;) { if (m) return (k << 6) + __builtin_ctzll(m); if (++k >= NW) return -1; m = a->w[k]; }
}

static void read_g6(const char *s) {
    const unsigned char *p = (const unsigned char *)s;
    if (*p == 126) { n = ((p[1]-63)<<12) | ((p[2]-63)<<6) | (p[3]-63); p += 4; }
    else { n = *p++ - 63; }
    if (n > MAXN) { fprintf(stderr, "n=%d > MAXN\n", n); exit(1); }
    NW = (n + 63) >> 6;
    for (int i = 0; i < n; i++) { bs_clear(&R[i]); bs_clear(&B[i]); }
    int bit = 0, cur = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (bit == 0) { cur = *p++ - 63; bit = 6; }
            bit--;
            if ((cur >> bit) & 1) { bs_set(&R[i], j); bs_set(&R[j], i); }
            else { bs_set(&B[i], j); bs_set(&B[j], i); }
        }
    }
}

static void write_sub_g6(const char *path, const int *verts, int m) {
    FILE *f = fopen(path, "w");
    if (!f) { perror("write_sub_g6"); exit(1); }
    if (m <= 62) fputc(m + 63, f);
    else { fputc(126, f); fputc(((m>>12)&63)+63, f); fputc(((m>>6)&63)+63, f); fputc((m&63)+63, f); }
    int cur = 0, cnt = 0;
    for (int j = 1; j < m; j++) {
        for (int i = 0; i < j; i++) {
            cur = (cur << 1) | bs_get(&R[verts[i]], verts[j]);
            if (++cnt == 6) { fputc(cur + 63, f); cur = 0; cnt = 0; }
        }
    }
    if (cnt) fputc((cur << (6 - cnt)) + 63, f);
    fputc('\n', f);
    fclose(f);
}

static void enum_blue_hits(const bs *P, int k, int depth) {
    if (found_cl >= cap_cl) return;
    if (k == 0) {
        found_cl++;
        for (int i = 0; i < depth; i++) vhit[stk[i]]++;
        return;
    }
    int rem = bs_pop(P);
    if (rem < k) return;
    if (k == 1) {
        for (int v = bs_next(P, 0); v >= 0 && found_cl < cap_cl; v = bs_next(P, v + 1)) {
            found_cl++;
            for (int i = 0; i < depth; i++) vhit[stk[i]]++;
            vhit[v]++;
        }
        return;
    }

    int order[MAXN], col[MAXN], m = 0;
    bs uncol = *P;
    int color_num = 0;
    while (!bs_empty(&uncol)) {
        color_num++;
        bs avail = uncol;
        while (!bs_empty(&avail)) {
            int v = bs_first(&avail);
            order[m] = v;
            col[m] = color_num;
            m++;
            bs_clr(&uncol, v);
            bs_clr(&avail, v);
            for (int i = 0; i < NW; i++) avail.w[i] &= ~B[v].w[i];
        }
    }
    if (color_num < k) return;

    bs sub = *P;
    for (int i = m - 1; i >= 0 && found_cl < cap_cl; i--) {
        if (col[i] < k) break;
        int v = order[i];
        bs_clr(&sub, v);
        bs Q;
        bs_and(&Q, &sub, &B[v]);
        if (bs_pop(&Q) >= k - 1) {
            stk[depth] = v;
            enum_blue_hits(&Q, k - 1, depth + 1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s t_blue target_n in.g6 out.g6 [cap=50000] [seed=1]\n", argv[0]);
        return 1;
    }
    T_sz = atoi(argv[1]);
    int target_n = atoi(argv[2]);
    const char *in_path = argv[3];
    const char *out_path = argv[4];
    cap_cl = (argc >= 6) ? atol(argv[5]) : 50000;
    uint64_t seed = (argc >= 7) ? strtoull(argv[6], NULL, 10) : 1;
    rs = seed * 0x9E3779B97F4A7C15ULL + 1;

    FILE *f = fopen(in_path, "r");
    static char line[1 << 18];
    if (!f || !fgets(line, sizeof line, f)) { perror("open"); return 1; }
    fclose(f);
    line[strcspn(line, "\r\n")] = 0;
    read_g6(line);

    bs_clear(&alive);
    for (int i = 0; i < n; i++) bs_set(&alive, i);
    int cur_n = n;

    while (cur_n > target_n) {
        memset(vhit, 0, sizeof vhit);
        found_cl = 0;
        enum_blue_hits(&alive, T_sz, 0);
        if (found_cl == 0) {
            fprintf(stderr, "ZERO BLUE K_%d ALREADY AT n=%d!! (target=%d)\n", T_sz, cur_n, target_n);
            break;
        }
        // Pick max-hit vertex (randomized tie-breaking, or top-3 if seed > 1)
        int best_v = -1, best_h = -1, ties = 0;
        for (int v = bs_next(&alive, 0); v >= 0; v = bs_next(&alive, v + 1)) {
            if (vhit[v] > best_h) { best_h = vhit[v]; best_v = v; ties = 1; }
            else if (vhit[v] == best_h && (rnd() % (++ties) == 0)) { best_v = v; }
        }
        if (seed > 1 && (rnd() % 4 == 0)) {
            // Slight diversification: pick among vertices with >= 85% of best_h
            int cand[MAXN], nc = 0;
            for (int v = bs_next(&alive, 0); v >= 0; v = bs_next(&alive, v + 1))
                if (vhit[v] * 100 >= best_h * 85) cand[nc++] = v;
            if (nc > 0) best_v = cand[rnd() % nc];
        }
        bs_clr(&alive, best_v);
        cur_n--;
        if (cur_n <= target_n + 5 || (cur_n % 5) == 0) {
            fprintf(stderr, "  n=%d: sampled_B=%ld%s del=%d(hits=%d)\n",
                cur_n + 1, found_cl, (found_cl >= cap_cl ? "+" : ""), best_v, best_h);
        }
    }

    // Final exact count (up to cap_cl * 4)
    memset(vhit, 0, sizeof vhit);
    found_cl = 0;
    cap_cl *= 4;
    enum_blue_hits(&alive, T_sz, 0);
    fprintf(stderr, "FINAL n=%d: B(K_%d)=%ld%s -> %s\n",
        cur_n, T_sz, found_cl, (found_cl >= cap_cl ? "+" : ""), out_path);

    int verts[MAXN], m = 0;
    for (int v = bs_next(&alive, 0); v >= 0; v = bs_next(&alive, v + 1)) verts[m++] = v;
    write_sub_g6(out_path, verts, m);
    return (found_cl == 0) ? 0 : 2;
}
