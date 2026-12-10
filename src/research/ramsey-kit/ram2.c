// Fast (s,t,n) Ramsey repair search with incremental per-edge clique counts. n <= 512.
// red (color 0) must avoid K_s, blue (color 1) must avoid K_t.
// Usage:
//   ram2 check s t file.g6
//   ram2 repair s t seed maxsteps file.g6 [add_vertices] [out.g6]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define W 8
#define MAXN (64*W)
typedef uint64_t u64;
typedef struct { u64 w[W]; } bs;

static int n, NW, S[2];
static bs G[2][MAXN];
static int *cnt;                 // cnt[u*MAXN+v]: forbidden cliques through edge uv in its current color
static int *badpos; static int *badlist; static int nbad;
static long cost;                // number of forbidden monochromatic cliques

static u64 rs;
static inline u64 rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }

static inline void bs_clear(bs *a){ memset(a,0,sizeof *a); }
static inline void bs_set(bs *a,int i){ a->w[i>>6]|=1ULL<<(i&63); }
static inline void bs_flip(bs *a,int i){ a->w[i>>6]^=1ULL<<(i&63); }
static inline int bs_get(const bs *a,int i){ return (a->w[i>>6]>>(i&63))&1; }
static inline int bs_pop(const bs *a){ int c=0; for(int k=0;k<NW;k++) c+=__builtin_popcountll(a->w[k]); return c; }
static inline void bs_and(bs *r,const bs *a,const bs *b){ for(int k=0;k<NW;k++) r->w[k]=a->w[k]&b->w[k]; }
static inline int bs_next(const bs *a,int from){
    int k=from>>6; if(k>=NW) return -1;
    u64 m=a->w[k]&(~0ULL<<(from&63));
    for(;;){ if(m) return (k<<6)+__builtin_ctzll(m); if(++k>=NW) return -1; m=a->w[k]; }
}
static inline void bs_above(bs *a,int i){ // keep bits > i
    int k=i>>6; for(int j=0;j<k;j++) a->w[j]=0;
    a->w[k] &= ((i&63)==63)?0:(~0ULL<<((i&63)+1));
}

static inline int E(int u,int v){ return u<v ? u*MAXN+v : v*MAXN+u; }
static inline int color(int u,int v){ return bs_get(&G[0][u],v)?0:1; }

static void bad_update(int e){
    int isbad = cnt[e]>0, at = badpos[e];
    if (isbad && at<0){ badpos[e]=nbad; badlist[nbad++]=e; }
    else if (!isbad && at>=0){ int last=badlist[--nbad]; badlist[at]=last; badpos[last]=at; badpos[e]=-1; }
}

// count k-cliques in P (graph c)
static long count_k(int c, const bs *P, int k){
    if (k==0) return 1;
    if (k==1) return bs_pop(P);
    long tot=0;
    for (int v=bs_next(P,0); v>=0; v=bs_next(P,v+1)){
        bs Q; bs_and(&Q,P,&G[c][v]); bs_above(&Q,v);
        if (k==2) tot+=bs_pop(&Q);
        else if (bs_pop(&Q)>=k-1) tot+=count_k(c,&Q,k-1);
    }
    return tot;
}

// enumerate k-cliques in P; for each, call fn(clique vertices)
static int stk[64];
typedef void (*cb_t)(int *vs,int k,void *ctx);
static void enum_k(int c,const bs *P,int k,int depth,cb_t fn,void *ctx){
    if (k==0){ fn(stk,depth,ctx); return; }
    for (int v=bs_next(P,0); v>=0; v=bs_next(P,v+1)){
        bs Q; bs_and(&Q,P,&G[c][v]); bs_above(&Q,v);
        if (k>1 && bs_pop(&Q)<k-1) continue;
        stk[depth]=v; enum_k(c,&Q,k-1,depth+1,fn,ctx);
    }
}

typedef struct { int u,v,delta; } upd_ctx;
static void apply_cb(int *vs,int k,void *vctx){
    upd_ctx *x=vctx; int a[64]; int m=0;
    a[m++]=x->u; a[m++]=x->v; for(int i=0;i<k;i++) a[m++]=vs[i];
    for (int i=0;i<m;i++) for (int j=i+1;j<m;j++){
        if (i==0 && j==1) continue;
        int e=E(a[i],a[j]); cnt[e]+=x->delta; bad_update(e);
    }
}

static void flip(int u,int v){
    int c=color(u,v), c2=1-c, e=E(u,v);
    bs P; bs_and(&P,&G[c][u],&G[c][v]);
    upd_ctx x={u,v,-1};
    long destroyed=cnt[e];
    enum_k(c,&P,S[c]-2,0,apply_cb,&x);
    for(int k=0;k<2;k++){ bs_flip(&G[k][u],v); bs_flip(&G[k][v],u); }
    bs_and(&P,&G[c2][u],&G[c2][v]);
    x.delta=+1;
    long created=count_k(c2,&P,S[c2]-2);
    enum_k(c2,&P,S[c2]-2,0,apply_cb,&x);
    cnt[e]=(int)created; bad_update(e);
    cost += created - destroyed;
}

static inline long would_create(int u,int v){
    int c2=1-color(u,v); bs P; bs_and(&P,&G[c2][u],&G[c2][v]);
    return count_k(c2,&P,S[c2]-2);
}

// pick a uniformly random forbidden clique through bad edge (u,v)
typedef struct { int pick[64]; int k; long seen; } pick_ctx;
static void pick_cb(int *vs,int k,void *vctx){
    pick_ctx *p=vctx; p->seen++;
    if (rnd()%p->seen==0){ p->k=k; memcpy(p->pick,vs,k*sizeof(int)); }
}

static char dump_tag; static int dump_v;
static void dump_cb(int *vs,int k,void *ctx){
    (void)ctx; printf("%c %d",dump_tag,dump_v); for(int i=0;i<k;i++) printf(" %d",vs[i]); putchar('\n');
}

static int read_g6(const char *s){
    int p,m;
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
    for (int j=1;j<n;j++) for (int i=0;i<j;i++){ bits=(bits<<1)|bs_get(&G[0][i],j); if(++k==6){ fputc(bits+63,f); bits=0; k=0; } }
    if(k){ bits<<=(6-k); fputc(bits+63,f); }
    fputc('\n',f); fflush(f);
}
static void exact(long *r,long *b){
    bs all; bs_clear(&all); for(int i=0;i<n;i++) bs_set(&all,i);
    *r=count_k(0,&all,S[0]); *b=count_k(1,&all,S[1]);
}

int main(int argc,char**argv){
    if (argc<5){ fprintf(stderr,"see header\n"); return 1; }
    S[0]=atoi(argv[2]); S[1]=atoi(argv[3]);
    static char line[300000];
    if (!strcmp(argv[1],"check")){
        FILE *f=fopen(argv[4],"r");
        while (fgets(line,sizeof line,f)){
            line[strcspn(line,"\r\n")]=0; if(!line[0]) continue;
            read_g6(line); make_blue(); long r,b; exact(&r,&b);
            printf("n=%d red_K%d=%ld blue_K%d=%ld\n",n,S[0],r,S[1],b);
        }
        return 0;
    }
    if (!strcmp(argv[1],"dump")){
        // print red K_{s-1} as "R v..." and blue K_{t-1} as "B v..." (one-vertex extension clauses)
        FILE *f=fopen(argv[4],"r"); if(!fgets(line,sizeof line,f)) return 1; fclose(f);
        line[strcspn(line,"\r\n")]=0; read_g6(line); make_blue();
        bs all; bs_clear(&all); for(int i=0;i<n;i++) bs_set(&all,i);
        for (int c=0;c<2;c++){
            int k=S[c]-1;
            for (int v=0; v<n; v++){
                if (k==1){ printf("%c %d\n",c?'B':'R',v); continue; }
                bs P; bs_and(&P,&all,&G[c][v]); bs_above(&P,v);
                dump_tag = c?'B':'R'; dump_v = v;
                enum_k(c,&P,k-1,0,dump_cb,NULL);
            }
        }
        return 0;
    }
    rs=strtoull(argv[4],0,10)*0x9E3779B97F4A7C15ULL+11;
    long maxsteps=atol(argv[5]);
    FILE *f=fopen(argv[6],"r"); if(!fgets(line,sizeof line,f)) return 1; fclose(f);
    line[strcspn(line,"\r\n")]=0;
    int add = argc>7 ? atoi(argv[7]) : 0;
    const char *outp = argc>8 ? argv[8] : NULL;
    read_g6(line);
    for (int a=0;a<add;a++){ int v=n++; NW=(n+63)/64; for(int u=0;u<v;u++) if(rnd()&1){ bs_set(&G[0][u],v); bs_set(&G[0][v],u);} }
    make_blue();
    cnt=calloc((size_t)MAXN*MAXN,sizeof(int)); badpos=malloc(sizeof(int)*MAXN*MAXN); badlist=malloc(sizeof(int)*MAXN*MAXN);
    for (size_t i=0;i<(size_t)MAXN*MAXN;i++) badpos[i]=-1;
    nbad=0; cost=0;
    // initial counts: enumerate every forbidden clique once via its lowest vertex pair
    for (int u=0;u<n;u++) for (int v=u+1;v<n;v++){
        int c=color(u,v); bs P; bs_and(&P,&G[c][u],&G[c][v]);
        long k=count_k(c,&P,S[c]-2); cnt[E(u,v)]=(int)k; bad_update(E(u,v));
    }
    { long r,b; exact(&r,&b); cost=r+b; }
    fprintf(stderr,"n=%d start: red_K%d+blue_K%d=%ld bad_edges=%d\n",n,S[0],S[1],cost,nbad);
    // phase 1: greedy descent over the new vertices' edges only
    for (int pass=0; add>0 && pass<50; pass++){
        int improved=0;
        for (int v=n-add; v<n; v++) for (int u=0; u<n; u++){
            if (u==v) continue;
            long d=would_create(u,v)-cnt[E(u,v)];
            if (d<0 || (d==0 && rnd()%4==0)){ flip(u,v); if(d<0) improved=1; }
        }
        if (!improved) break;
    }
    if (add>0) fprintf(stderr,"after new-vertex descent: cost=%ld bad_edges=%d\n",cost,nbad);
    long *tabu=calloc((size_t)MAXN*MAXN,sizeof(long));
    long best=cost; clock_t t0=clock();
    long step;
    for (step=1; step<=maxsteps && cost>0; step++){
        int e0=badlist[rnd()%nbad]; int u0=e0/MAXN, v0=e0%MAXN, c=color(u0,v0);
        bs P; bs_and(&P,&G[c][u0],&G[c][v0]);
        pick_ctx pc={.k=0,.seen=0};
        enum_k(c,&P,S[c]-2,0,pick_cb,&pc);
        int Q[64]; int m=0; Q[m++]=u0; Q[m++]=v0; for(int i=0;i<pc.k;i++) Q[m++]=pc.pick[i];
        int bu=-1,bv=-1; long bd=1L<<60; int ties=0;
        for (int i=0;i<m;i++) for (int j=i+1;j<m;j++){
            int u=Q[i],v=Q[j],e=E(u,v);
            long d=would_create(u,v)-cnt[e];
            if (tabu[e]>=step && cost+d>=best) continue;
            if (d<bd){ bd=d; bu=u; bv=v; ties=1; }
            else if (d==bd && rnd()%(++ties)==0){ bu=u; bv=v; }
        }
        if (bu<0){ int i=rnd()%m, j=rnd()%m; if(i==j) continue; bu=Q[i]; bv=Q[j]; }
        flip(bu,bv);
        tabu[E(bu,bv)]=step+(long)(rnd()%(n/4+3));
        if (cost<best) best=cost;
        if (step%100000==0) fprintf(stderr,"step=%ld cost=%ld best=%ld bad_edges=%d %.1fs\n",step,cost,best,nbad,(double)(clock()-t0)/CLOCKS_PER_SEC);
    }
    long r,b; exact(&r,&b);
    fprintf(stderr,"end step=%ld cost_tracked=%ld exact red=%ld blue=%ld time=%.1fs\n",step,cost,r,b,(double)(clock()-t0)/CLOCKS_PER_SEC);
    if (r+b!=cost){ fprintf(stderr,"BUG: tracked cost mismatch\n"); return 2; }
    if (r==0 && b==0){ if(outp){ FILE *o=fopen(outp,"a"); write_g6(o); fclose(o);} write_g6(stdout); }
    return 0;
}
