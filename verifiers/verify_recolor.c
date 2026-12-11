/*
 * verify_recolor.c — Full-graph exact Ramsey verifier with no symmetry assumptions.
 *
 * Greedy-colouring branch and bound that recolours the candidate set at every node
 * and branches on a vertex of the last colour class. This is the same algorithm as
 * the Lean checker in lean/RamseyLean/Checker.lean, but in C. It differs from
 * verify_bbmc.c, which colours once per node and branches through the colour order.
 *
 * Usage: ./verify_recolor <s> <t> <graph.g6>     (n <= 512)
 * Exits 0 iff G has no K_s and the complement of G has no K_t.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define NW 8
#define MAXN (64 * NW)
typedef struct { uint64_t w[NW]; } bs;

static int N;
static bs H[MAXN];
static uint64_t nodes;

static int pop(const bs *a) { int c = 0; for (int k = 0; k < NW; k++) c += __builtin_popcountll(a->w[k]); return c; }
static int empty(const bs *a) { uint64_t x = 0; for (int k = 0; k < NW; k++) x |= a->w[k]; return x == 0; }
static int low(const bs *a) { for (int k = 0; k < NW; k++) if (a->w[k]) return k * 64 + __builtin_ctzll(a->w[k]); return -1; }
static void clr(bs *a, int i) { a->w[i >> 6] &= ~(1ULL << (i & 63)); }
static void set(bs *a, int i) { a->w[i >> 6] |= 1ULL << (i & 63); }

/* 1 iff H has a clique of size k inside P */
static int search(bs P, int k) {
    nodes++;
    if (k == 0) return 1;
    if (pop(&P) < k) return 0;
    bs rem = P; int classes = 0, lastv = -1;
    while (!empty(&rem)) {               /* greedy partition of P into independent sets */
        classes++;
        bs cur = rem, cls; memset(&cls, 0, sizeof cls);
        while (!empty(&cur)) {
            int v = low(&cur);
            clr(&cur, v); clr(&rem, v); set(&cls, v);
            for (int j = 0; j < NW; j++) cur.w[j] &= ~H[v].w[j];
        }
        lastv = low(&cls);
    }
    if (classes < k) return 0;           /* a clique meets each class at most once */
    bs Q = P, in; clr(&Q, lastv);
    for (int j = 0; j < NW; j++) in.w[j] = Q.w[j] & H[lastv].w[j];
    if (search(in, k - 1)) return 1;     /* cliques through lastv */
    return search(Q, k);                 /* cliques avoiding lastv */
}

static void load(const char *path, int complement) {
    FILE *f = fopen(path, "r");
    if (!f) { perror("fopen"); exit(2); }
    static char buf[1 << 20];
    if (!fgets(buf, sizeof buf, f)) { fprintf(stderr, "empty file\n"); exit(2); }
    fclose(f);
    unsigned char *p = (unsigned char *)buf;
    if (!strncmp(buf, ">>graph6<<", 10)) p += 10;
    if (*p == 126) { N = ((p[1] - 63) << 12) | ((p[2] - 63) << 6) | (p[3] - 63); p += 4; }
    else N = *p++ - 63;
    if (N <= 0 || N > MAXN) { fprintf(stderr, "n=%d unsupported (max %d)\n", N, MAXN); exit(2); }
    memset(H, 0, sizeof H);
    int bit = 0, cur = 0;
    for (int j = 1; j < N; j++)
        for (int i = 0; i < j; i++) {
            if (!bit) { cur = *p++ - 63; bit = 6; }
            bit--;
            if (((cur >> bit) & 1) ^ complement) { set(&H[i], j); set(&H[j], i); }
        }
}

static int run(const char *path, int complement, int k, double *sec, uint64_t *cnt) {
    load(path, complement);
    bs all; memset(&all, 0, sizeof all);
    for (int i = 0; i < N; i++) set(&all, i);
    nodes = 0; clock_t c = clock();
    int r = search(all, k);
    *sec = (double)(clock() - c) / CLOCKS_PER_SEC; *cnt = nodes;
    return r;
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "Usage: %s <s> <t> <graph.g6>\n", argv[0]); return 2; }
    int s = atoi(argv[1]), t = atoi(argv[2]);
    double rs, bs_; uint64_t rn, bn;
    int hr = run(argv[3], 0, s, &rs, &rn);
    int hb = run(argv[3], 1, t, &bs_, &bn);
    printf("n=%d has_red_K%d=%d (nodes=%llu, %.1fs) has_blue_K%d=%d (nodes=%llu, %.1fs) => %s\n",
           N, s, hr, (unsigned long long)rn, rs, t, hb, (unsigned long long)bn, bs_,
           (!hr && !hb) ? "VALID_RAMSEY_WITNESS" : "INVALID");
    return (!hr && !hb) ? 0 : 1;
}
