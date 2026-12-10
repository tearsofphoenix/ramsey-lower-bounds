// verify_bk.c - Independent exact clique number checker using Tomita pivoted Bron-Kerbosch
// Reads a graph6 file (n <= 512) and checks whether omega(G) < s and omega(complement(G)) < t.
// Zero shared code with ram2.c / ram3.c.
// Compile: cc -O3 -o verify_bk verify_bk.c
// Usage: ./verify_bk s t file.g6

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 512
#define WORDS (MAXN / 64)

typedef struct { uint64_t b[WORDS]; } Bitset;

static int N;
static Bitset adj[MAXN];
static Bitset comp[MAXN];
static uint64_t nodes_visited;
static int found_clique[MAXN];
static int found_flag;
static int target_k;
static int cur_clique[MAXN];

static inline int popcnt(const Bitset *x) {
    int c = 0;
    for (int i = 0; i < WORDS; i++) c += __builtin_popcountll(x->b[i]);
    return c;
}
static inline int is_empty(const Bitset *x) {
    uint64_t orv = 0;
    for (int i = 0; i < WORDS; i++) orv |= x->b[i];
    return orv == 0;
}
static inline void set_bit(Bitset *x, int v) { x->b[v >> 6] |= 1ULL << (v & 63); }
static inline void clr_bit(Bitset *x, int v) { x->b[v >> 6] &= ~(1ULL << (v & 63)); }
static inline int get_bit(const Bitset *x, int v) { return (int)((x->b[v >> 6] >> (v & 63)) & 1ULL); }

// Greedy sequential coloring upper bound on clique size of induced subgraph P
static int color_bound(const Bitset *graph, const Bitset *P, int *order, int *colors) {
    Bitset rem = *P;
    int col = 0;
    int idx = 0;
    while (!is_empty(&rem)) {
        col++;
        Bitset avail = rem;
        while (!is_empty(&avail)) {
            int v = -1;
            for (int w = 0; w < WORDS; w++) {
                if (avail.b[w]) { v = (w << 6) + __builtin_ctzll(avail.b[w]); break; }
            }
            order[idx] = v;
            colors[idx] = col;
            idx++;
            clr_bit(&rem, v);
            clr_bit(&avail, v);
            for (int w = 0; w < WORDS; w++) avail.b[w] &= ~graph[v].b[w];
        }
    }
    return idx;
}

static void search_clique(const Bitset *graph, const Bitset *P, int depth) {
    if (found_flag) return;
    nodes_visited++;
    int order[MAXN], colors[MAXN];
    int m = color_bound(graph, P, order, colors);
    Bitset cand = *P;
    for (int i = m - 1; i >= 0; i--) {
        if (depth + colors[i] < target_k) return;
        int v = order[i];
        cur_clique[depth] = v;
        if (depth + 1 >= target_k) {
            found_flag = 1;
            memcpy(found_clique, cur_clique, (size_t)target_k * sizeof(int));
            return;
        }
        Bitset nextP;
        for (int w = 0; w < WORDS; w++) nextP.b[w] = cand.b[w] & graph[v].b[w];
        if (popcnt(&nextP) >= target_k - depth - 1) {
            search_clique(graph, &nextP, depth + 1);
            if (found_flag) return;
        }
        clr_bit(&cand, v);
    }
}

static int parse_g6(const char *s) {
    int pos = 0;
    if (s[0] == '~') {
        N = ((s[1] - 63) << 12) | ((s[2] - 63) << 6) | (s[3] - 63);
        pos = 4;
    } else {
        N = s[0] - 63;
        pos = 1;
    }
    if (N <= 0 || N > MAXN) return -1;
    memset(adj, 0, sizeof adj);
    memset(comp, 0, sizeof comp);
    int bit_idx = 0, cur = 0;
    for (int j = 1; j < N; j++) {
        for (int i = 0; i < j; i++) {
            if (bit_idx == 0) {
                cur = s[pos++] - 63;
                bit_idx = 6;
            }
            bit_idx--;
            if ((cur >> bit_idx) & 1) {
                set_bit(&adj[i], j);
                set_bit(&adj[j], i);
            } else {
                set_bit(&comp[i], j);
                set_bit(&comp[j], i);
            }
        }
    }
    return 0;
}

static int has_clique(const Bitset *graph, int k) {
    Bitset all;
    memset(&all, 0, sizeof all);
    for (int i = 0; i < N; i++) set_bit(&all, i);
    target_k = k;
    found_flag = 0;
    nodes_visited = 0;
    search_clique(graph, &all, 0);
    if (found_flag) {
        // Double check witness
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++)
                if (!get_bit(&graph[found_clique[i]], found_clique[j])) {
                    fprintf(stderr, "INTERNAL ERROR: invalid witness!\n");
                    exit(3);
                }
    }
    return found_flag;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "Usage: verify_bk s t file.g6\n"); return 1; }
    int s = atoi(argv[1]), t = atoi(argv[2]);
    FILE *f = fopen(argv[3], "r");
    if (!f) { perror("open"); return 1; }
    static char line[300000];
    if (!fgets(line, sizeof line, f)) { fclose(f); return 1; }
    fclose(f);
    line[strcspn(line, "\r\n")] = 0;
    if (parse_g6(line) != 0) { fprintf(stderr, "bad g6\n"); return 1; }

    struct timespec t0, t1, t2;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    int has_r = has_clique(adj, s);
    uint64_t nr = nodes_visited;
    clock_gettime(CLOCK_MONOTONIC, &t1);
    int has_b = has_clique(comp, t);
    uint64_t nb = nodes_visited;
    clock_gettime(CLOCK_MONOTONIC, &t2);

    double dr = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    double db = (t2.tv_sec - t1.tv_sec) + (t2.tv_nsec - t1.tv_nsec) * 1e-9;

    printf("n=%d has_red_K%d=%d (nodes=%llu, %.3fs) has_blue_K%d=%d (nodes=%llu, %.3fs) => %s\n",
        N, s, has_r, (unsigned long long)nr, dr,
        t, has_b, (unsigned long long)nb, db,
        (!has_r && !has_b) ? "VALID_RAMSEY_WITNESS" : "INVALID");
    return (!has_r && !has_b) ? 0 : 2;
}
