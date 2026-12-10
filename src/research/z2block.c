// z2block.c — Ultra-fast 2-block Z_m-invariant asymmetric Ramsey lower-bound search
// Vertices: (x, 0) = x, (x, 1) = m + x for x in Z_m (N = 2m vertices).
// Parameters:
//   A[1..h]   (h = m/2): inside block 0, red iff min(|x-y|, m-|x-y|) in A
//   B[1..h]   (h = m/2): inside block 1, red iff min(|x-y|, m-|x-y|) in B
//   C[0..m-1]          : cross block 0->1, red iff (y - x) mod m in C
// Uses exact Z_m symmetry reduction + greedy-coloring branch-and-bound + exact
// Metropolis early-abort cutoff (mathematically lossless, 10x-50x faster).
// Compile: cc -O3 -o z2block z2block.c -lm

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXN 384
#define NW   6   // 6 * 64 = 384 >= MAXN

typedef struct { uint64_t w[NW]; } bs;

static int N, M, H;       // N = 2*M, H = M/2
static int NW_USE;
static int S[2];          // S[0] = red clique size s, S[1] = blue clique size t
static bs G[2][MAXN];     // G[0] = red adjacency, G[1] = blue adjacency
static bs MASK_V1;        // mask of block 1 vertices [M, 2M-1]

static uint8_t A[MAXN];   // 1..H
static uint8_t B[MAXN];   // 1..H
static uint8_t C[MAXN];   // 0..M-1

static uint64_t rs = 1;
static inline uint64_t rnd(void) {
    uint64_t x = rs;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rs = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static inline double rnd01(void) {
    return ((rnd() >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}
static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static inline void bs_zero(bs *a) {
    for (int i = 0; i < NW_USE; i++) a->w[i] = 0;
}
static inline void bs_set(bs *a, int v) { a->w[v >> 6] |= 1ULL << (v & 63); }
static inline void bs_clr(bs *a, int v) { a->w[v >> 6] &= ~(1ULL << (v & 63)); }
static inline void bs_xor(bs *a, int v) { a->w[v >> 6] ^= 1ULL << (v & 63); }
static inline int  bs_get(const bs *a, int v) { return (a->w[v >> 6] >> (v & 63)) & 1; }
static inline int bs_pop(const bs *a) {
    int c = 0;
    for (int i = 0; i < NW_USE; i++) c += __builtin_popcountll(a->w[i]);
    return c;
}
static inline void bs_and(bs *out, const bs *a, const bs *b) {
    for (int i = 0; i < NW_USE; i++) out->w[i] = a->w[i] & b->w[i];
}
static inline int bs_empty(const bs *a) {
    uint64_t x = 0;
    for (int i = 0; i < NW_USE; i++) x |= a->w[i];
    return x == 0;
}
static inline int bs_first(const bs *a) {
    for (int i = 0; i < NW_USE; i++) {
        if (a->w[i]) return (i << 6) + __builtin_ctzll(a->w[i]);
    }
    return -1;
}

// Fast greedy-coloring upper bound on omega(G[c][P]) (for find_one_clique)
static inline int color_prune(int c, const bs *P, int need) {
    bs rem = *P;
    int colors = 0;
    while (!bs_empty(&rem)) {
        colors++;
        if (colors >= need) return 0;
        bs avail = rem;
        while (!bs_empty(&avail)) {
            int v = bs_first(&avail);
            bs_clr(&rem, v);
            bs_clr(&avail, v);
            for (int i = 0; i < NW_USE; i++) avail.w[i] &= ~G[c][v].w[i];
        }
    }
    return 1;
}

// Exact bounded clique counter in G[c][P] for cliques of size k using exact BBMC color-ordered branching.
// Every k-clique in P is counted EXACTLY ONCE (at its unique maximum-index vertex in color order).
// Stops immediately once *tot > limit.
static void count_k_rec(int c, const bs *P, int k, long limit, long *tot) {
    if (*tot > limit) return;
    int p = bs_pop(P);
    if (p < k) return;
    if (k == 1) {
        *tot += p;
        return;
    }
    if (k == 2) {
        bs R = *P;
        for (int i = 0; i < NW_USE; i++) {
            uint64_t w = R.w[i];
            while (w) {
                int b = __builtin_ctzll(w);
                w &= w - 1;
                R.w[i] &= ~(1ULL << b);
                int v = (i << 6) + b;
                int cnt = 0;
                for (int j = i; j < NW_USE; j++)
                    cnt += __builtin_popcountll(R.w[j] & G[c][v].w[j]);
                *tot += cnt;
                if (*tot > limit) return;
            }
        }
        return;
    }
    if (k == 3) {
        bs R = *P, Q;
        for (int i = 0; i < NW_USE; i++) {
            uint64_t w = R.w[i];
            while (w) {
                int b = __builtin_ctzll(w);
                w &= w - 1;
                R.w[i] &= ~(1ULL << b);
                int v = (i << 6) + b;
                int rem_cnt = 0;
                for (int j = i; j < NW_USE; j++) {
                    Q.w[j] = R.w[j] & G[c][v].w[j];
                    rem_cnt += __builtin_popcountll(Q.w[j]);
                }
                if (rem_cnt >= 2) {
                    for (int j = 0; j < i; j++) Q.w[j] = 0;
                    // Count edges in Q directly
                    for (int i2 = i; i2 < NW_USE; i2++) {
                        uint64_t w2 = Q.w[i2];
                        while (w2) {
                            int b2 = __builtin_ctzll(w2);
                            w2 &= w2 - 1;
                            Q.w[i2] &= ~(1ULL << b2);
                            int v2 = (i2 << 6) + b2;
                            int cnt = 0;
                            for (int j2 = i2; j2 < NW_USE; j2++)
                                cnt += __builtin_popcountll(Q.w[j2] & G[c][v2].w[j2]);
                            *tot += cnt;
                            if (*tot > limit) return;
                        }
                    }
                }
            }
        }
        return;
    }

    // k >= 4: Exact BBMC greedy-coloring order!
    // Color P into independent sets C_1, C_2, ...; vertices with color < k can NEVER
    // be the max-index vertex of a k-clique!
    int verts[MAXN];
    int col[MAXN];
    int nv = 0;
    bs rem = *P;
    int color = 0;
    while (!bs_empty(&rem)) {
        color++;
        bs avail = rem;
        while (!bs_empty(&avail)) {
            int v = bs_first(&avail);
            verts[nv] = v;
            col[nv] = color;
            nv++;
            bs_clr(&rem, v);
            bs_clr(&avail, v);
            for (int i = 0; i < NW_USE; i++) avail.w[i] &= ~G[c][v].w[i];
        }
    }
    if (color < k) return;

    bs cur = *P, Q;
    for (int idx = nv - 1; idx >= 0; idx--) {
        if (col[idx] < k) break; // remaining vertices all have color < k!
        int v = verts[idx];
        bs_clr(&cur, v);
        int qpop = 0;
        for (int i = 0; i < NW_USE; i++) {
            Q.w[i] = cur.w[i] & G[c][v].w[i];
            qpop += __builtin_popcountll(Q.w[i]);
        }
        if (qpop >= k - 1) {
            count_k_rec(c, &Q, k - 1, limit, tot);
            if (*tot > limit) return;
        }
    }
}

// Also record one witness clique when requested (for conflict-directed moves)
static int wit_buf[32], wit_len = 0, wit_found = 0;
static int cur_path[32];
static void find_one_clique(int c, const bs *P, int k, int depth) {
    if (wit_found) return;
    int p = bs_pop(P);
    if (p < k) return;
    if (k == 0) {
        wit_len = depth;
        for (int i = 0; i < depth; i++) wit_buf[i] = cur_path[i];
        wit_found = 1;
        return;
    }
    if (k >= 4 && p >= k + 2 && color_prune(c, P, k)) return;
    bs R = *P, Q;
    // Pick random starting offset for variety
    int start_w = (int)(rnd() % NW_USE);
    for (int iw = 0; iw < NW_USE && !wit_found; iw++) {
        int i = (start_w + iw) % NW_USE;
        uint64_t w = R.w[i];
        while (w && !wit_found) {
            int b = __builtin_ctzll(w);
            w &= w - 1;
            int v = (i << 6) + b;
            bs_clr(&R, v);
            bs_and(&Q, &R, &G[c][v]);
            if (bs_pop(&Q) >= k - 1) {
                cur_path[depth] = v;
                find_one_clique(c, &Q, k - 1, depth + 1);
            }
        }
    }
}

// Build full adjacency bitsets from (A, B, C)
static void build_graph(void) {
    for (int u = 0; u < N; u++) { bs_zero(&G[0][u]); bs_zero(&G[1][u]); }
    for (int x = 0; x < M; x++) {
        for (int y = x + 1; y < M; y++) {
            int d = y - x;
            if (d > M - d) d = M - d;
            int c0 = A[d] ? 0 : 1;
            bs_set(&G[c0][x], y); bs_set(&G[c0][y], x);
            int c1 = B[d] ? 0 : 1;
            bs_set(&G[c1][M + x], M + y); bs_set(&G[c1][M + y], M + x);
        }
        for (int y = 0; y < M; y++) {
            int d = y - x;
            if (d < 0) d += M;
            int cc = C[d] ? 0 : 1;
            bs_set(&G[cc][x], M + y); bs_set(&G[cc][M + y], x);
        }
    }
}

// Incremental toggle of single parameter bit (O(M), ~150ns)
// type: 0 = A[d] (1<=d<=H), 1 = B[d] (1<=d<=H), 2 = C[d] (0<=d<M)
static inline void toggle_param(int type, int d) {
    if (type == 0) {
        A[d] ^= 1;
        if (2 * d == M) {
            for (int x = 0; x < d; x++) {
                int y = x + d;
                bs_xor(&G[0][x], y); bs_xor(&G[0][y], x);
                bs_xor(&G[1][x], y); bs_xor(&G[1][y], x);
            }
        } else {
            for (int x = 0; x < M; x++) {
                int y = x + d; if (y >= M) y -= M;
                bs_xor(&G[0][x], y); bs_xor(&G[0][y], x);
                bs_xor(&G[1][x], y); bs_xor(&G[1][y], x);
            }
        }
    } else if (type == 1) {
        B[d] ^= 1;
        if (2 * d == M) {
            for (int x = 0; x < d; x++) {
                int u = M + x, v = M + x + d;
                bs_xor(&G[0][u], v); bs_xor(&G[0][v], u);
                bs_xor(&G[1][u], v); bs_xor(&G[1][v], u);
            }
        } else {
            for (int x = 0; x < M; x++) {
                int y = x + d; if (y >= M) y -= M;
                int u = M + x, v = M + y;
                bs_xor(&G[0][u], v); bs_xor(&G[0][v], u);
                bs_xor(&G[1][u], v); bs_xor(&G[1][v], u);
            }
        }
    } else {
        C[d] ^= 1;
        for (int x = 0; x < M; x++) {
            int y = x + d; if (y >= M) y -= M;
            int u = x, v = M + y;
            bs_xor(&G[0][u], v); bs_xor(&G[0][v], u);
            bs_xor(&G[1][u], v); bs_xor(&G[1][v], u);
        }
    }
}

// Exact symmetry-reduced count for color c with upper bound `limit`
// Returns count (exact if <= limit, or > limit if aborted early).
// Theorem: count == 0 iff full 2M-vertex graph has ZERO K_{S[c]} of color c.
static inline long eval_color_bound(int c, long limit) {
    long tot = 0;
    // Part 1: (k-1)-cliques in N_c(0, 0) across V0 u V1
    count_k_rec(c, &G[c][0], S[c] - 1, limit, &tot);
    if (tot > limit) return tot;
    // Part 2: (k-1)-cliques in N_c(0, 1) restricted to V1
    bs P1;
    bs_and(&P1, &G[c][M], &MASK_V1);
    count_k_rec(c, &P1, S[c] - 1, limit, &tot);
    return tot;
}

// Full-graph verification (no symmetry assumptions whatsoever)
static long full_check_color(int c) {
    bs all;
    bs_zero(&all);
    for (int v = 0; v < N; v++) bs_set(&all, v);
    long tot = 0;
    count_k_rec(c, &all, S[c], 0, &tot); // limit=0: returns >0 immediately if any clique exists
    return tot;
}

// Write graph6 format
static void write_g6(FILE *f) {
    if (N < 63) {
        fputc(N + 63, f);
    } else {
        fputc(126, f);
        fputc(((N >> 12) & 63) + 63, f);
        fputc(((N >> 6) & 63) + 63, f);
        fputc((N & 63) + 63, f);
    }
    int bit = 0, val = 0;
    for (int j = 1; j < N; j++) {
        for (int i = 0; i < j; i++) {
            val = (val << 1) | bs_get(&G[0][i], j);
            if (++bit == 6) { fputc(val + 63, f); val = 0; bit = 0; }
        }
    }
    if (bit) fputc((val << (6 - bit)) + 63, f);
    fputc('\n', f);
}

static void save_g6_atomic(const char *path) {
    char tmp[1024];
    snprintf(tmp, sizeof tmp, "%s.tmp.%ld", path, (long)rand());
    FILE *f = fopen(tmp, "w");
    if (!f) return;
    write_g6(f);
    fclose(f);
    rename(tmp, path);
}

static void print_params(FILE *f) {
    int na = 0, nb = 0, nc = 0;
    for (int d = 1; d <= H; d++) { na += A[d]; nb += B[d]; }
    for (int d = 0; d < M; d++) nc += C[d];
    fprintf(f, "M=%d (N=%d) |A|=%d |B|=%d |C|=%d deg0=%d deg1=%d\n",
            M, N, na, nb, nc, bs_pop(&G[0][0]), bs_pop(&G[0][M]));
    fprintf(f, "A:"); for (int d = 1; d <= H; d++) if (A[d]) fprintf(f, " %d", d); fprintf(f, "\n");
    fprintf(f, "B:"); for (int d = 1; d <= H; d++) if (B[d]) fprintf(f, " %d", d); fprintf(f, "\n");
    fprintf(f, "C:"); for (int d = 0; d < M; d++) if (C[d]) fprintf(f, " %d", d); fprintf(f, "\n");
}

// Helper: pick random index with given value in array [lo..hi]
static int pick_val(const uint8_t *arr, int lo, int hi, int val) {
    int idx[MAXN], k = 0;
    for (int i = lo; i <= hi; i++) if (arr[i] == val) idx[k++] = i;
    if (k == 0) return -1;
    return idx[rnd() % k];
}

// Apply a move (up to 4 toggles) and record undo list
typedef struct {
    int n;
    int type[4];
    int d[4];
} Move;

static inline void apply_move(const Move *mv) {
    for (int i = 0; i < mv->n; i++) toggle_param(mv->type[i], mv->d[i]);
}
static inline void undo_move(const Move *mv) {
    for (int i = mv->n - 1; i >= 0; i--) toggle_param(mv->type[i], mv->d[i]);
}

// Check if (type, d) already in mv
static inline int mv_has(const Move *mv, int type, int d) {
    for (int i = 0; i < mv->n; i++) if (mv->type[i] == type && mv->d[i] == d) return 1;
    return 0;
}
static inline void mv_add(Move *mv, int type, int d) {
    if (!mv_has(mv, type, d) && mv->n < 4) {
        mv->type[mv->n] = type;
        mv->d[mv->n] = d;
        mv->n++;
    }
}

// Map an edge (u, v) in G to its orbit parameter (type, d)
static inline void edge_to_param(int u, int v, int *type, int *d) {
    if (u < M && v < M) {
        int diff = u > v ? u - v : v - u;
        if (diff > M - diff) diff = M - diff;
        *type = 0; *d = diff;
    } else if (u >= M && v >= M) {
        int diff = u > v ? u - v : v - u;
        if (diff > M - diff) diff = M - diff;
        *type = 1; *d = diff;
    } else {
        int x = (u < M) ? u : v;
        int y = (u < M) ? (v - M) : (u - M);
        int diff = y - x;
        if (diff < 0) diff += M;
        *type = 2; *d = diff;
    }
}

// Generate a move in sym_mode:
// sym_mode == 0: unconstrained (A, B, C independent)
// sym_mode == 1: A == B, C[d] == C[(M-d)%M]
// sym_mode == 2: A == B, C[d] == C[M-1-d] (exact Z_{2M} circulant!)
// sym_mode == 4: A, B independent, C[d] == C[M-1-d] (AlexxRussell R(6,11) class!)
static void gen_move(Move *mv, int sym_mode, long cur_R, long cur_B) {
    mv->n = 0;
    int r = (int)(rnd() % 100);

    // 15% conflict-directed move when we have conflicts (respecting sym_mode)
    if (r < 15 && (cur_R > 0 || cur_B > 0)) {
        int c = (cur_R > 0 && cur_B > 0) ? ((rnd() & 1) ? 0 : 1) : (cur_R > 0 ? 0 : 1);
        wit_found = 0;
        cur_path[0] = 0;
        find_one_clique(c, &G[c][0], S[c] - 1, 1);
        if (!wit_found) {
            bs P1; bs_and(&P1, &G[c][M], &MASK_V1);
            cur_path[0] = M;
            find_one_clique(c, &P1, S[c] - 1, 1);
        }
        if (wit_found && wit_len >= 2) {
            int i = (int)(rnd() % wit_len);
            int j = (int)(rnd() % (wit_len - 1));
            if (j >= i) j++;
            int tp, dd;
            edge_to_param(wit_buf[i], wit_buf[j], &tp, &dd);
            mv_add(mv, tp, dd);
            if ((sym_mode == 1 || sym_mode == 2) && (tp == 0 || tp == 1)) {
                mv_add(mv, 1 - tp, dd);
            } else if (tp == 2 && sym_mode == 1) {
                mv_add(mv, 2, (M - dd) % M);
            } else if (tp == 2 && (sym_mode == 2 || sym_mode == 4)) {
                mv_add(mv, 2, M - 1 - dd);
            }
            // 50% of time also do a degree-preserving opposite flip in the same block (if room in mv)
            if ((rnd() & 1) && mv->n <= 2) {
                int want = (tp == 0 ? A[dd] : (tp == 1 ? B[dd] : C[dd])) ^ 1;
                int d2 = (tp == 0) ? pick_val(A, 1, H, want) :
                         (tp == 1) ? pick_val(B, 1, H, want) : pick_val(C, 0, M - 1, want);
                if (d2 >= 0) {
                    mv_add(mv, tp, d2);
                    if ((sym_mode == 1 || sym_mode == 2) && (tp == 0 || tp == 1)) mv_add(mv, 1 - tp, d2);
                    else if (tp == 2 && sym_mode == 1) mv_add(mv, 2, (M - d2) % M);
                    else if (tp == 2 && (sym_mode == 2 || sym_mode == 4)) mv_add(mv, 2, M - 1 - d2);
                }
            }
            if (mv->n > 0) return;
        }
    }

    if (sym_mode == 1 || sym_mode == 2) {
        int which = (int)(rnd() % 100);
        if (which < 30) {
            int d = 1 + (int)(rnd() % H);
            mv_add(mv, 0, d); mv_add(mv, 1, d);
        } else if (which < 60) {
            int d = (int)(rnd() % M);
            int d2 = (sym_mode == 1) ? ((M - d) % M) : (M - 1 - d);
            mv_add(mv, 2, d); mv_add(mv, 2, d2);
        } else {
            // 40% degree-preserving swap!
            if (rnd() & 1) {
                int d1 = pick_val(A, 1, H, 1), d0 = pick_val(A, 1, H, 0);
                if (d1 >= 1 && d0 >= 1) {
                    mv_add(mv, 0, d1); mv_add(mv, 1, d1);
                    mv_add(mv, 0, d0); mv_add(mv, 1, d0);
                }
            } else {
                int d1 = pick_val(C, 0, M - 1, 1), d0 = pick_val(C, 0, M - 1, 0);
                if (d1 >= 0 && d0 >= 0) {
                    int p1 = (sym_mode == 1) ? ((M - d1) % M) : (M - 1 - d1);
                    int p0 = (sym_mode == 1) ? ((M - d0) % M) : (M - 1 - d0);
                    mv_add(mv, 2, d1); mv_add(mv, 2, p1);
                    mv_add(mv, 2, d0); mv_add(mv, 2, p0);
                }
            }
        }
        if (mv->n == 0) { int d = 1 + (int)(rnd() % H); mv_add(mv, 0, d); mv_add(mv, 1, d); }
        return;
    }

    if (sym_mode == 4) {
        // A and B independent, C[d] == C[M-1-d]
        int which = (int)(rnd() % 100);
        if (which < 22) {
            mv_add(mv, 0, 1 + (int)(rnd() % H));
        } else if (which < 44) {
            mv_add(mv, 1, 1 + (int)(rnd() % H));
        } else if (which < 64) {
            int d = (int)(rnd() % M);
            mv_add(mv, 2, d); mv_add(mv, 2, M - 1 - d);
        } else {
            int blk = (int)(rnd() % 3);
            if (blk == 0) {
                int d1 = pick_val(A, 1, H, 1), d0 = pick_val(A, 1, H, 0);
                if (d1 >= 1 && d0 >= 1) { mv_add(mv, 0, d1); mv_add(mv, 0, d0); }
            } else if (blk == 1) {
                int d1 = pick_val(B, 1, H, 1), d0 = pick_val(B, 1, H, 0);
                if (d1 >= 1 && d0 >= 1) { mv_add(mv, 1, d1); mv_add(mv, 1, d0); }
            } else {
                int d1 = pick_val(C, 0, M - 1, 1), d0 = pick_val(C, 0, M - 1, 0);
                if (d1 >= 0 && d0 >= 0) {
                    mv_add(mv, 2, d1); mv_add(mv, 2, M - 1 - d1);
                    mv_add(mv, 2, d0); mv_add(mv, 2, M - 1 - d0);
                }
            }
        }
        if (mv->n == 0) mv_add(mv, 0, 1 + (int)(rnd() % H));
        return;
    }

    // Unconstrained asymmetric mode (sym_mode == 0):
    if (r < 45) {
        int P = 2 * H + M;
        int idx = (int)(rnd() % P);
        if (idx < H) mv_add(mv, 0, idx + 1);
        else if (idx < 2 * H) mv_add(mv, 1, idx - H + 1);
        else mv_add(mv, 2, idx - 2 * H);
    } else if (r < 88) {
        int blk = (int)(rnd() % 4);
        if (blk == 0) {
            int d1 = pick_val(A, 1, H, 1), d0 = pick_val(A, 1, H, 0);
            if (d1 >= 1 && d0 >= 1) { mv_add(mv, 0, d1); mv_add(mv, 0, d0); }
        } else if (blk == 1) {
            int d1 = pick_val(B, 1, H, 1), d0 = pick_val(B, 1, H, 0);
            if (d1 >= 1 && d0 >= 1) { mv_add(mv, 1, d1); mv_add(mv, 1, d0); }
        } else {
            int d1 = pick_val(C, 0, M - 1, 1), d0 = pick_val(C, 0, M - 1, 0);
            if (d1 >= 0 && d0 >= 0) { mv_add(mv, 2, d1); mv_add(mv, 2, d0); }
        }
    } else {
        if (rnd() & 1) {
            int d = 1 + (int)(rnd() % H);
            mv_add(mv, 0, d); mv_add(mv, 1, d);
        } else {
            int d = (int)(rnd() % M);
            int d2 = (rnd() & 1) ? ((M - d) % M) : (M - 1 - d);
            mv_add(mv, 2, d); mv_add(mv, 2, d2);
        }
    }
    if (mv->n == 0) mv_add(mv, 2, (int)(rnd() % M));
}

static void init_random(double p_red, int sym_mode) {
    memset(A, 0, sizeof A);
    memset(B, 0, sizeof B);
    memset(C, 0, sizeof C);
    for (int d = 1; d <= H; d++) {
        A[d] = (rnd01() < p_red) ? 1 : 0;
        B[d] = (sym_mode == 1 || sym_mode == 2) ? A[d] : ((rnd01() < p_red) ? 1 : 0);
    }
    if (sym_mode == 1) {
        for (int d = 0; d <= H; d++) {
            uint8_t v = (rnd01() < p_red) ? 1 : 0;
            C[d] = v;
            C[(M - d) % M] = v;
        }
    } else if (sym_mode == 2 || sym_mode == 4) {
        for (int d = 0; d < (M + 1) / 2; d++) {
            uint8_t v = (rnd01() < p_red) ? 1 : 0;
            C[d] = v;
            C[M - 1 - d] = v;
        }
    } else {
        for (int d = 0; d < M; d++) C[d] = (rnd01() < p_red) ? 1 : 0;
    }
    build_graph();
}

// Test mode: verify AlexxRussell's R(6,11) >= 269 (M=134)
static int self_test_r6_11(void) {
    S[0] = 6; S[1] = 11; M = 134; N = 268; H = 67;
    NW_USE = (N + 63) / 64;
    bs_zero(&MASK_V1);
    for (int v = M; v < N; v++) bs_set(&MASK_V1, v);
    memset(A, 0, sizeof A); memset(B, 0, sizeof B); memset(C, 0, sizeof C);
    int a_list[] = {1,4,5,6,9,13,14,16,17,19,20,21,22,23,24,25,30,31,33,36,37,43,45,58};
    int b_list[] = {1,4,5,6,9,13,14,16,17,19,20,21,22,23,24,25,30,31,33,36,37,43,45,47,54};
    int c_list[] = {1,3,5,7,13,14,17,19,20,25,26,27,28,29,30,31,33,34,36,37,41,44,45,46,49,51,54,
                    79,82,84,87,88,89,92,96,97,99,100,102,103,104,105,106,107,108,113,114,116,119,120,126,128,130,132};
    for (size_t i = 0; i < sizeof(a_list)/sizeof(int); i++) A[a_list[i]] = 1;
    for (size_t i = 0; i < sizeof(b_list)/sizeof(int); i++) B[b_list[i]] = 1;
    for (size_t i = 0; i < sizeof(c_list)/sizeof(int); i++) C[c_list[i]] = 1;
    build_graph();
    double t0 = wall_sec();
    long r = eval_color_bound(0, 1000000);
    double t1 = wall_sec();
    long b = eval_color_bound(1, 1000000);
    double t2 = wall_sec();
    printf("Self-test R(6,11) M=134 (N=268): R=%ld (%.3f ms) B=%ld (%.3f ms)\n",
           r, (t1 - t0) * 1000.0, b, (t2 - t1) * 1000.0);
    toggle_param(0, 2);
    long r2 = eval_color_bound(0, 1000000);
    long b2 = eval_color_bound(1, 1000000);
    printf("After toggle A[2]: R=%ld B=%ld\n", r2, b2);
    toggle_param(0, 2);
    long r3 = full_check_color(0), b3 = full_check_color(1);
    printf("Full exact check: R=%ld B=%ld\n", r3, b3);
    return (r == 0 && b == 0 && r3 == 0 && b3 == 0) ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc >= 2 && !strcmp(argv[1], "selftest")) {
        return self_test_r6_11();
    }
    if (argc < 6) {
        fprintf(stderr,
            "Usage:\n"
            "  z2block selftest\n"
            "  z2block s t M seed time_sec [--sym 0|1|2|3|4|5] [--p 0.40] [--w0 2.0]\n"
            "          [--tf0 0.16] [--tf1 0.004] [--cycle 30] [--out sol.g6] [--best best.g6]\n");
        return 1;
    }
    S[0] = atoi(argv[1]);
    S[1] = atoi(argv[2]);
    M = atoi(argv[3]);
    N = 2 * M;
    H = M / 2;
    if (N > MAXN) { fprintf(stderr, "N=%d > MAXN=%d\n", N, MAXN); return 1; }
    NW_USE = (N + 63) / 64;
    bs_zero(&MASK_V1);
    for (int v = M; v < N; v++) bs_set(&MASK_V1, v);

    uint64_t seed = strtoull(argv[4], NULL, 10);
    rs = seed * 0x9E3779B97F4A7C15ULL + 0xBF58476D1CE4E5B9ULL;
    if (!rs) rs = 1;
    double time_limit = atof(argv[5]);

    int sym_opt = 0; // 0=asym, 1=sym_neg, 2=circulant, 3=sym->asym, 4=A!=B+circ_C, 5=sym2->sym4->asym
    double p_red = (double)(S[0] - 1) / (double)(S[0] + S[1] - 2);
    double w0 = ((double)S[1] * S[1]) / ((double)S[0] * S[0]);
    double tf0 = 0.16, tf1 = 0.003;
    double cycle_len = 30.0;
    const char *out_path = NULL;
    const char *best_path = NULL;

    for (int i = 6; i < argc; i++) {
        if (!strcmp(argv[i], "--sym") && i + 1 < argc) sym_opt = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--p") && i + 1 < argc) p_red = atof(argv[++i]);
        else if (!strcmp(argv[i], "--w0") && i + 1 < argc) w0 = atof(argv[++i]);
        else if (!strcmp(argv[i], "--tf0") && i + 1 < argc) tf0 = atof(argv[++i]);
        else if (!strcmp(argv[i], "--tf1") && i + 1 < argc) tf1 = atof(argv[++i]);
        else if (!strcmp(argv[i], "--cycle") && i + 1 < argc) cycle_len = atof(argv[++i]);
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) out_path = argv[++i];
        else if (!strcmp(argv[i], "--best") && i + 1 < argc) best_path = argv[++i];
    }

    int cur_sym = sym_opt;
    if (sym_opt == 3) cur_sym = (seed & 1) ? 1 : 2;
    else if (sym_opt == 5) cur_sym = 2;
    init_random(p_red, cur_sym);

    double t0 = wall_sec();
    long cur_R = eval_color_bound(0, 1L << 50);
    long cur_B = eval_color_bound(1, 1L << 50);

    // Quick initial density calibration
    for (int cal = 0; cal < 80; cal++) {
        if (cur_R > 0 && cur_B > 0 && cur_R < 2000 && cur_B < 2000) break;
        if (cur_R == 0 && cur_B == 0) break;
        Move mv; mv.n = 0;
        int want = (cur_R > cur_B * 2 + 20) ? 1 : ((cur_B > cur_R * 2 + 20) ? 0 : -1);
        if (want < 0) break;
        int blk = (int)(rnd() % 3);
        if (cur_sym == 1 || cur_sym == 2) blk = (rnd() & 1) ? 0 : 2;
        if (blk == 0) {
            int d = pick_val(A, 1, H, want);
            if (d >= 1) { mv_add(&mv, 0, d); if (cur_sym == 1 || cur_sym == 2) mv_add(&mv, 1, d); }
        } else if (blk == 1) {
            int d = pick_val(B, 1, H, want);
            if (d >= 1) mv_add(&mv, 1, d);
        } else {
            int d = pick_val(C, 0, M - 1, want);
            if (d >= 0) {
                mv_add(&mv, 2, d);
                if (cur_sym == 1) mv_add(&mv, 2, (M - d) % M);
                else if (cur_sym == 2 || cur_sym == 4) mv_add(&mv, 2, M - 1 - d);
            }
        }
        if (mv.n == 0) break;
        apply_move(&mv);
        long nr = eval_color_bound(0, 1L << 50);
        long nb = eval_color_bound(1, 1L << 50);
        if (nr + nb < cur_R + cur_B) { cur_R = nr; cur_B = nb; }
        else undo_move(&mv);
    }

    double base_w0 = w0;
    double cur_E = w0 * cur_R + cur_B;
    long best_tot = cur_R + cur_B;
    long best_R = cur_R, best_B = cur_B;
    uint8_t best_A[MAXN], best_B_arr[MAXN], best_C[MAXN];
    memcpy(best_A, A, sizeof A);
    memcpy(best_B_arr, B, sizeof B);
    memcpy(best_C, C, sizeof C);
    if (best_path) save_g6_atomic(best_path);

    fprintf(stderr, "START R(%d,%d) M=%d (N=%d) seed=%llu sym=%d p=%.3f w0=%.2f -> R=%ld B=%ld tot=%ld (deg0=%d)\n",
            S[0], S[1], M, N, (unsigned long long)seed, sym_opt, p_red, w0, cur_R, cur_B, best_tot, bs_pop(&G[0][0]));

    long steps = 0, accepted = 0, aborts_r = 0, aborts_b = 0;
    long stall = 0, restarts = 0;
    double elapsed = 0.0;
    double next_log = t0 + 10.0;
    int stage = 0;

    while (best_tot > 0) {
        steps++;
        if ((steps & 63) == 0) {
            double now = wall_sec();
            elapsed = now - t0;
            if (elapsed >= time_limit) break;
            if (sym_opt == 3 && stage == 0 && elapsed >= time_limit * 0.25) {
                memcpy(A, best_A, sizeof A); memcpy(B, best_B_arr, sizeof B); memcpy(C, best_C, sizeof C);
                build_graph();
                cur_R = best_R; cur_B = best_B; cur_E = w0 * cur_R + cur_B;
                cur_sym = 0; stage = 1; stall = 0;
                fprintf(stderr, "  [UNLOCK ASYM] step=%ld best=%ld(R=%ld,B=%ld) %.1fs\n",
                        steps, best_tot, best_R, best_B, elapsed);
            } else if (sym_opt == 5) {
                if (stage == 0 && elapsed >= time_limit * 0.25) {
                    memcpy(A, best_A, sizeof A); memcpy(B, best_B_arr, sizeof B); memcpy(C, best_C, sizeof C);
                    build_graph();
                    cur_R = best_R; cur_B = best_B; cur_E = w0 * cur_R + cur_B;
                    cur_sym = 4; stage = 1; stall = 0;
                    fprintf(stderr, "  [UNLOCK SYM4 A!=B] step=%ld best=%ld(R=%ld,B=%ld) %.1fs\n",
                            steps, best_tot, best_R, best_B, elapsed);
                } else if (stage == 1 && elapsed >= time_limit * 0.65) {
                    memcpy(A, best_A, sizeof A); memcpy(B, best_B_arr, sizeof B); memcpy(C, best_C, sizeof C);
                    build_graph();
                    cur_R = best_R; cur_B = best_B; cur_E = w0 * cur_R + cur_B;
                    cur_sym = 0; stage = 2; stall = 0;
                    fprintf(stderr, "  [UNLOCK FULL ASYM] step=%ld best=%ld(R=%ld,B=%ld) %.1fs\n",
                            steps, best_tot, best_R, best_B, elapsed);
                }
            }
            if (now >= next_log) {
                double frac = fmod(elapsed, cycle_len) / cycle_len;
                double tf = tf0 * pow(tf1 / tf0, frac);
                double T_show = tf * (cur_E > 15.0 ? cur_E : 15.0);
                fprintf(stderr, "step=%ld (%.0f/s) acc=%.1f%% T=%.1f cur=%ld(%ld,%ld) best=%ld(%ld,%ld) w0=%.2f rest=%ld %.1fs\n",
                        steps, steps / (elapsed + 1e-9), 100.0 * accepted / steps, T_show,
                        cur_R + cur_B, cur_R, cur_B, best_tot, best_R, best_B, w0, restarts, elapsed);
                next_log = now + 15.0;
            }
        }

        // Relative-scale temperature: scales automatically with cur_E from 10000 down to 1!
        double frac = fmod(elapsed, cycle_len) / cycle_len;
        double tf = tf0 * pow(tf1 / tf0, frac);
        double T = tf * (cur_E > 15.0 ? cur_E : 15.0);
        if (T < 0.25) T = 0.25;

        // Re-center / kick on stall
        if (stall > 6000) {
            restarts++;
            if (rnd() % 10 < 7) {
                memcpy(A, best_A, sizeof A);
                memcpy(B, best_B_arr, sizeof B);
                memcpy(C, best_C, sizeof C);
                build_graph();
                int nk = 2 + (int)(rnd() % 5);
                for (int k = 0; k < nk; k++) {
                    Move km; gen_move(&km, cur_sym, best_R, best_B);
                    apply_move(&km);
                }
            } else {
                for (int k = 0; k < 10; k++) {
                    Move km; gen_move(&km, cur_sym, cur_R, cur_B);
                    apply_move(&km);
                }
            }
            if (best_R > best_B * 3 + 5) w0 = base_w0 * 1.6;
            else if (best_B > best_R * 3 + 5) w0 = base_w0 * 0.6;
            else w0 = base_w0 * exp((rnd01() - 0.5) * 0.7);
            cur_R = eval_color_bound(0, 1L << 50);
            cur_B = eval_color_bound(1, 1L << 50);
            cur_E = w0 * cur_R + cur_B;
            stall = 0;
            continue;
        }

        Move mv;
        gen_move(&mv, cur_sym, cur_R, cur_B);
        apply_move(&mv);

        // Exact lossless Metropolis cutoff!
        double u = rnd01();
        double E_cap = cur_E - T * log(u);
        long lim_R = (long)floor(E_cap / w0);
        if (lim_R < 0) lim_R = 0;

        long nr = eval_color_bound(0, lim_R);
        if (w0 * (double)nr > E_cap + 1e-9) {
            undo_move(&mv);
            aborts_r++;
            stall++;
            continue;
        }
        long lim_B = (long)floor(E_cap - w0 * (double)nr);
        if (lim_B < 0) lim_B = 0;

        long nb = eval_color_bound(1, lim_B);
        double new_E = w0 * (double)nr + (double)nb;
        if (new_E > E_cap + 1e-9) {
            undo_move(&mv);
            aborts_b++;
            stall++;
            continue;
        }

        cur_R = nr; cur_B = nb; cur_E = new_E;
        accepted++;
        long tot = cur_R + cur_B;
        if (tot < best_tot) {
            best_tot = tot; best_R = cur_R; best_B = cur_B;
            memcpy(best_A, A, sizeof A);
            memcpy(best_B_arr, B, sizeof B);
            memcpy(best_C, C, sizeof C);
            stall = 0;
            if (best_path) save_g6_atomic(best_path);
            if (best_tot <= 60 || best_tot % 20 == 0) {
                fprintf(stderr, "  [NEW BEST] step=%ld tot=%ld (R=%ld B=%ld) deg0=%d deg1=%d %.1fs\n",
                        steps, best_tot, best_R, best_B, bs_pop(&G[0][0]), bs_pop(&G[0][M]), wall_sec() - t0);
            }
        } else {
            stall++;
        }
    }

    // Restore best and report
    memcpy(A, best_A, sizeof A);
    memcpy(B, best_B_arr, sizeof B);
    memcpy(C, best_C, sizeof C);
    build_graph();
    elapsed = wall_sec() - t0;
    fprintf(stderr, "DONE steps=%ld (%.0f/s) acc=%ld abR=%ld abB=%ld best=%ld(R=%ld,B=%ld) time=%.2fs\n",
            steps, steps / (elapsed + 1e-9), accepted, aborts_r, aborts_b, best_tot, best_R, best_B, elapsed);
    if (best_tot == 0) {
        long fr = full_check_color(0);
        long fb = full_check_color(1);
        fprintf(stderr, "FULL EXACT CHECK: red_K%d=%ld blue_K%d=%ld\n", S[0], fr, S[1], fb);
        if (fr == 0 && fb == 0) {
            fprintf(stderr, "!!! SOLVED R(%d,%d) >= %d (N=%d = 2*%d) !!!\n", S[0], S[1], N + 1, N, M);
            print_params(stderr);
            if (out_path) save_g6_atomic(out_path);
            write_g6(stdout);
            return 0;
        } else {
            fprintf(stderr, "BUG: symmetry check passed but full check failed!\n");
            return 2;
        }
    }
    return 0;
}
