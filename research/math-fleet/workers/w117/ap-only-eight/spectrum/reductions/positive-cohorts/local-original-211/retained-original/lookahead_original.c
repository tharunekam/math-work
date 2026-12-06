/* A source-only 278-cell hitting search. A word is the one-based ordinal of an
   unhit positive row. Children choose its live cells in ascending input order. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { N=278, MAX_EDGES=2280, CW=(N+63)/64, EW=(MAX_EDGES+63)/64 };
typedef uint64_t Bits;
typedef struct { Bits cell[CW]; } Cells;
typedef struct { Cells ban, red; Bits needed[EW]; } State;
typedef struct { int length, cell[17]; Cells mask; } Edge;
typedef struct { unsigned char length; short cell[3]; } Third;

static Edge edges[MAX_EDGES];
static int edge_count;
static Bits incidence[N][EW];
static Cells pairs[N];
static Third third[N][N];
static FILE *proof;
static uint64_t count, cap, conflicts, forced, splits;
static int model_found, capped;
static State full_model;
static inline void add(Cells *m,int c){m->cell[c/64] |= UINT64_C(1)<<(c%64);}
static inline int has(const Cells *m,int c){return (m->cell[c/64]>>(c%64))&1;}
static void fail(const char *why){fprintf(stderr,"%s\n",why);exit(2);}
static unsigned short original_ordinal[MAX_EDGES];
static void apply_edge_order(const char *path){
    FILE *input=fopen(path,"rb");
    if(!input)fail("could not read the edge-order file");
    Edge saved[MAX_EDGES];
    unsigned char used[MAX_EDGES]={0};
    memcpy(saved,edges,sizeof(edges));
    memset(incidence,0,sizeof(incidence));
    for(int i=0;i<edge_count;i++){
        int lo=fgetc(input), hi=fgetc(input);
        if(lo==EOF||hi==EOF)fail("truncated edge permutation");
        int source=lo+(hi<<8);
        if(source>=edge_count||used[source])fail("invalid edge permutation");
        used[source]=1;
        edges[i]=saved[source];
        original_ordinal[i]=(unsigned short)(source+1);
        for(int j=0;j<edges[i].length;j++){
            int c=edges[i].cell[j];
            incidence[c][i/64]|=UINT64_C(1)<<(i%64);
        }
    }
    if(fgetc(input)!=EOF)fail("trailing permutation");
    fclose(input);
}

static int paint(State *s,int c){
    if(has(&s->ban,c)||has(&s->red,c)) return 0;
    for(int w=0;w<EW;w++) s->needed[w]&=~incidence[c][w];
    for(int w=0;w<CW;w++){
        s->ban.cell[w]|=pairs[c].cell[w];
        for(Bits q=s->red.cell[w];q;q&=q-1){
            int r=w*64+__builtin_ctzll(q);
            Third *t=&third[c][r];
            for(int k=0;k<t->length;k++) add(&s->ban,t->cell[k]);
        }
    }
    add(&s->red,c);
    return 1;
}
static int choose(const State *s,int *candidates){
    int best=-1,min=N+1;
    for(int w=0;w<EW;w++) for(Bits bits=s->needed[w];bits;bits&=bits-1){
        int id=64*w+__builtin_ctzll(bits),n=0;
        const Cells *e=&edges[id].mask;
        for(int k=0;k<CW;k++) n+=__builtin_popcountll(e->cell[k]&~s->ban.cell[k]);
        if(n<min){best=id;min=n;if(!min){*candidates=0;return best;}}
    }
    *candidates=min;return best;
}
static int lookahead_bound=3;
/* Score an alternative by following genuine forced source rows. A closed
   alternative receives the smallest continuation score. Search still emits
   the full source ordinal for every chosen row, including forced choices. */
static int after_forced(State s){
    for(int steps=0;steps<6;steps++){
        int n=0,id=choose(&s,&n);
        if(id<0)return 1000000;
        if(n==0)return 0;
        if(n>=2){
            int blue=0;
            for(int w=0;w<CW;w++)blue+=__builtin_popcountll(s.ban.cell[w]);
            return 10000*n-100*steps+(N-blue);
        }
        Edge *e=&edges[id];for(int i=0;i<e->length;i++)if(!has(&s.ban,e->cell[i])){
            if(!paint(&s,e->cell[i]))fail("lookahead forced source state");
            break;
        }
    }
    return 1000;
}
static int lookahead(const State *s,int fallback,int target){
    int best=fallback, examined=0,lowest=0x7fffffff;
    for(int w=0;w<EW;w++)for(Bits bits=s->needed[w];bits;bits&=bits-1){
        int id=64*w+__builtin_ctzll(bits);Edge *e=&edges[id];int n=0;
        for(int k=0;k<CW;k++)n+=__builtin_popcountll(e->mask.cell[k]&~s->ban.cell[k]);
        if(n!=target)continue;
        State parent=*s;int score=0;
        for(int j=0;j<e->length;j++){
            int x=e->cell[j];if(has(&parent.ban,x))continue;
            State child=parent;if(!paint(&child,x))fail("lookahead branch state");
            score+=after_forced(child);add(&parent.ban,x);
        }
        if(score<lowest){lowest=score;best=id;}
        if(++examined>=12||!score)return best;
    }
    return best;
}
static void search(State state,int branch_depth){
    if(count>=cap){capped=1;return;}
    int choices=0,id=choose(&state,&choices);
    if(id<0){model_found=1;full_model=state;return;}
    if(choices>=2&&branch_depth<lookahead_bound)id=lookahead(&state,id,choices);
    count++;unsigned ordinal=original_ordinal[id];
    fputc(ordinal&255,proof);fputc((ordinal>>8)&255,proof);
    if(!choices){conflicts++;return;}
    if(choices==1)forced++;else splits++;
    Edge *e=&edges[id];
    for(int j=0;j<e->length;j++){
        int c=e->cell[j];if(has(&state.ban,c))continue;
        State child=state;
        if(!paint(&child,c))fail("wrong selected red");
        search(child,branch_depth+(choices>1));
        if(capped||model_found)return;
        add(&state.ban,c);
    }
}
static void load(FILE *f,State *state){
    int n,declared,items=0;
    if(fscanf(f,"p cnf %d %d",&n,&declared)!=2||n!=N||declared!=21602)fail("wrong canonical header");
    int v;
    while(fscanf(f,"%d",&v)==1){
        int row[17],k=0;
        while(v){if(k==17||abs(v)>N)fail("literal overflow");row[k++]=v;if(fscanf(f,"%d",&v)!=1)fail("truncated row");}
        if(!k)fail("empty original row");
        items++;
        if(row[0]>0){
            if(!(k==15||k==17)||edge_count==MAX_EDGES)fail("positive geometry");
            Edge *e=&edges[edge_count];e->length=k;
            for(int j=0;j<k;j++){
                int c=row[j]-1;
                if(c<0||(j&&row[j]<=row[j-1]))fail("positive order");
                e->cell[j]=c;add(&e->mask,c);
                incidence[c][edge_count/64]|=UINT64_C(1)<<(edge_count%64);
            }
            state->needed[edge_count/64]|=UINT64_C(1)<<(edge_count%64);edge_count++;
        }else{
            for(int j=0;j<k;j++){if(row[j]>=0)fail("mixed original row");row[j]=-row[j]-1;}
            if(k==1)add(&state->ban,row[0]);
            else if(k==2){add(&pairs[row[0]],row[1]);add(&pairs[row[1]],row[0]);}
            else if(k==3){
                for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(i!=j){
                    Third *t=&third[row[i]][row[j]];if(t->length>=3)fail("too many triple completions");
                    t->cell[t->length++]=(short)row[3-i-j];
                }
            }else fail("unknown negative row");
        }
    }
    if(items!=declared||edge_count!=2279)fail("wrong clause inventory");
}
int main(int argc,char **argv){
    if(argc<5)fail("usage: hit original.cnf proof.u16 max_words lit...");
    FILE *f=fopen(argv[1],"r");if(!f)fail("source open");
    State s={0};load(f,&s);fclose(f);
    const char *order=getenv("W117_EDGE_ORDER");
    if(order)apply_edge_order(order);
    else for(int j=0;j<edge_count;j++)original_ordinal[j]=(unsigned short)(j+1);
    proof=fopen(argv[2],"wb");if(!proof)fail("tape open");
    cap=strtoull(argv[3],NULL,10);
    for(int i=4;i<argc;i++){
        int v=atoi(argv[i]);if(!v||abs(v)>N)fail("bad guard");
        if(v<0)add(&s.ban,-v-1);
    }
    for(int i=4;i<argc;i++){int v=atoi(argv[i]);if(v>0&&!paint(&s,v-1))fail("initial red conflict");}
    const char *depth=getenv("W117_LOOKAHEAD");if(depth)lookahead_bound=atoi(depth);
    clock_t start=clock();search(s,0);
    if(fclose(proof)!=0)fail("tape write");
    printf("status=%s visits=%llu conflict=%llu forced=%llu branch=%llu cpu=%.3f\n",
           capped?"bounded":model_found?"model":"excluded",(unsigned long long)count,(unsigned long long)conflicts,
           (unsigned long long)forced,(unsigned long long)splits,(double)(clock()-start)/CLOCKS_PER_SEC);
    if(model_found){for(int i=0;i<N;i++)if(has(&full_model.red,i))printf("%d ",i+1);puts("");}
    return capped?0:model_found?10:20;
}
