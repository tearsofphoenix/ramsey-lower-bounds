// General (s,t,n) Ramsey search: red has no K_s, blue has no K_t. n <= 512.
// Modes:
//   ram check s t file.g6               -> print #red K_s, #blue K_t per graph
//   ram repair s t seed maxiter file.g6 [extend]
//       load graph; if extend>0 add that many vertices with random edges; tabu-repair; print solution
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define W 8
#define MAXN (64*W)
typedef uint64_t u64;
typedef struct { u64 w[W]; } bs;

static int n, S[2], NW;
static bs G[2][MAXN];   // G[0] red, G[1] blue

static inline void bs_clear(bs *a){ memset(a,0,sizeof *a); }
static inline void bs_set(bs *a,int i){ a->w[i>>6] |= 1ULL<<(i&63); }
static inline void bs_flip(bs *a,int i){ a->w[i>>6] ^= 1ULL<<(i&63); }
static inline int bs_get(const bs *a,int i){ return (a->w[i>>6]>>(i&63))&1; }
static inline bs bs_and(const bs *a,const bs *b){ bs r; for(int k=0;k<NW;k++) r.w[k]=a->w[k]&b->w[k]; for(int k=NW;k<W;k++) r.w[k]=0; return r; }
static inline int bs_empty(const bs *a){ for(int k=0;k<NW;k++) if(a->w[k]) return 0; return 1; }
static inline int bs_pop(const bs *a){ int c=0; for(int k=0;k<NW;k++) c+=__builtin_popcountll(a->w[k]); return c; }
static inline int bs_next(const bs *a,int from){ // first set bit >= from, or -1
    int k=from>>6; if(k>=NW) return -1;
    u64 m = a->w[k] & (~0ULL << (from&63));
    while(1){ if(m) return (k<<6)+__builtin_ctzll(m); if(++k>=NW) return -1; m=a->w[k]; }
}
static inline void bs_drop_upto(bs *a,int i){ // clear bits <= i
    int k=i>>6; for(int j=0;j<k;j++) a->w[j]=0;
    a->w[k] &= (i&63)==63 ? 0 : (~0ULL << ((i&63)+1));
}

// number of k-cliques inside set P in graph c (cap to avoid blow-up)
static long cliques(int c, bs P, int k){
    if (k==0) return 1;
    if (k==1) return bs_pop(&P);
    if (bs_pop(&P) < k) return 0;
    long tot=0;
    for (int v=bs_next(&P,0); v>=0; v=bs_next(&P,v+1)){
        bs Q = bs_and(&P,&G[c][v]); bs_drop_upto(&Q,v);
        if (k==2) tot += bs_pop(&Q);
        else if (bs_pop(&Q) >= k-1) tot += cliques(c,Q,k-1);
    }
    return tot;
}

static inline int color(int u,int v){ return bs_get(&G[0][u],v)?0:1; }
// forbidden monochromatic cliques through edge uv in its current color
static inline long through(int u,int v,int c){ bs P=bs_and(&G[c][u],&G[c][v]); return cliques(c,P,S[c]-2); }

static long total_cost(void){
    long tot=0;
    for (int u=0;u<n;u++) for (int v=u+1;v<n;v++){ int c=color(u,v); tot += through(u,v,c); }
    return tot; // each bad clique counted C(s,2) times; fine as a cost, report exact counts separately
}

static void flip(int u,int v){ for(int c=0;c<2;c++){ bs_flip(&G[c][u],v); bs_flip(&G[c][v],u);} }

static u64 rs;
static inline u64 rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }

static int read_g6(const char *s){
    int p=0; int m;
    if (s[0]==126){ m=((s[1]-63)<<12)|((s[2]-63)<<6)|(s[3]-63); p=4; } else { m=s[0]-63; p=1; }
    n=m; NW=(n+63)/64;
    for(int i=0;i<MAXN;i++){ bs_clear(&G[0][i]); bs_clear(&G[1][i]); }
    int k=0,cur=0;
    for (int j=1;j<n;j++) for (int i=0;i<j;i++){
        if(!k){ cur=s[p++]-63; k=6; }
        k--; if((cur>>k)&1){ bs_set(&G[0][i],j); bs_set(&G[0][j],i); }
    }
    return m;
}
static void make_blue(void){
    for(int u=0;u<n;u++){ bs_clear(&G[1][u]); for(int v=0;v<n;v++) if(v!=u && !bs_get(&G[0][u],v)) bs_set(&G[1][u],v); }
}
static void write_g6(FILE *f){
    if (n<63) fputc(n+63,f); else { fputc(126,f); fputc(((n>>12)&63)+63,f); fputc(((n>>6)&63)+63,f); fputc((n&63)+63,f); }
    int bits=0,k=0;
    for (int j=1;j<n;j++) for (int i=0;i<j;i++){
        bits=(bits<<1)|bs_get(&G[0][i],j); if(++k==6){ fputc(bits+63,f); bits=0;k=0; }
    }
    if(k){ bits<<=(6-k); fputc(bits+63,f); }
    fputc('\n',f); fflush(f);
}

// exact clique counts in whole graph
static void exact_counts(long *r,long *b){
    bs all; bs_clear(&all); for(int i=0;i<n;i++) bs_set(&all,i);
    *r = cliques(0,all,S[0]); *b = cliques(1,all,S[1]);
}

int main(int argc,char**argv){
    if (argc<5){ fprintf(stderr,"usage: see header\n"); return 1; }
    S[0]=atoi(argv[2]); S[1]=atoi(argv[3]);
    static char line[200000];
    if (!strcmp(argv[1],"check")){
        FILE *f=fopen(argv[4],"r");
        while (fgets(line,sizeof line,f)){
            line[strcspn(line,"\r\n")]=0; if(!line[0]) continue;
            read_g6(line); make_blue(); long r,b; exact_counts(&r,&b);
            printf("n=%d red_K%d=%ld blue_K%d=%ld\n",n,S[0],r,S[1],b);
        }
        return 0;
    }
    // repair
    rs = strtoull(argv[4],0,10)*0x9E3779B97F4A7C15ULL+7;
    long maxiter=atol(argv[5]);
    FILE *f=fopen(argv[6],"r"); if(!fgets(line,sizeof line,f)) return 1; fclose(f);
    line[strcspn(line,"\r\n")]=0;
    int ext = argc>7 ? atoi(argv[7]) : 0;
    read_g6(line);
    for (int e=0;e<ext;e++){ int v=n++; NW=(n+63)/64; for(int u=0;u<v;u++) if(rnd()&1){ bs_set(&G[0][u],v); bs_set(&G[0][v],u);} }
    make_blue();
    int E=n*(n-1)/2;
    long *tabu=calloc(E,sizeof(long));
    #define EID(u,v) ((v)*((v)-1)/2+(u))
    long cost=total_cost(), best=cost;
    fprintf(stderr,"n=%d start cost=%ld\n",n,cost);
    // candidate edges: edges inside a currently violated clique, found from a random bad edge each step
    int *cu=malloc(sizeof(int)*E), *cv=malloc(sizeof(int)*E);
    long it;
    for (it=1; it<=maxiter && cost>0; it++){
        // collect bad edges (edges lying in some forbidden clique)
        int nc=0;
        for (int v=1; v<n; v++) for (int u=0; u<v; u++){
            int c=color(u,v); if (through(u,v,c)>0){ cu[nc]=u; cv[nc]=v; nc++; }
        }
        int bu=-1,bv=-1; long bd=1L<<60; int ties=0;
        for (int i=0;i<nc;i++){
            int u=cu[i],v=cv[i],c=color(u,v);
            bs P=bs_and(&G[1-c][u],&G[1-c][v]);
            long d = cliques(1-c,P,S[1-c]-2) - through(u,v,c);
            int ok = tabu[EID(u,v)]<it || cost+d<best;
            if(!ok) continue;
            if (d<bd){ bd=d; bu=u; bv=v; ties=1; }
            else if (d==bd && rnd()%(++ties)==0){ bu=u; bv=v; }
        }
        if (bu<0) continue;
        flip(bu,bv); cost+=bd;
        tabu[EID(bu,bv)] = it + 5 + (long)(rnd()%10);
        if (cost<best){ best=cost; }
        if (it%200==0) fprintf(stderr,"it=%ld cost=%ld best=%ld bad_edges=%d\n",it,cost,best,nc);
    }
    long r,b; exact_counts(&r,&b);
    fprintf(stderr,"end it=%ld red_K%d=%ld blue_K%d=%ld\n",it,S[0],r,S[1],b);
    if (r==0 && b==0) write_g6(stdout);
    return 0;
}
