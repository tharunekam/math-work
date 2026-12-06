#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N = 278, MASK_WORDS = 5, POSITIVE_ROWS = 2279 };
typedef struct { uint64_t a[MASK_WORDS]; } Mask;
typedef struct { int n, cells[17]; Mask bits; } Row;

static Mask triple[N][N], pair[N], units;
static Row positive[POSITIVE_ROWS];
static int nr, reds[N], nred;
static FILE *tape, *frontier;
static int signed_suffix[N], suffix_size, frontier_count;
static void record_open(void) {
    if(frontier_count++)fputc(',',frontier);
    fputc('[',frontier);
    for(int i=0;i<suffix_size;i++)fprintf(frontier,"%s%d",i?",":"",signed_suffix[i]);
    fputc(']',frontier);
}
static uint64_t visits, end_conflicts, forced, split;
static int max_depth;

static void fail(const char *s) { fprintf(stderr,"%s\n",s); exit(2); }
static void add(Mask *m,int i) { m->a[i/64] |= UINT64_C(1) << (i%64); }
static int has(const Mask *m,int i) { return (m->a[i/64]>>(i%64))&1; }
static void join(Mask *m,const Mask *n) { for(int j=0;j<MASK_WORDS;j++)m->a[j]|=n->a[j]; }
static int meet(const Mask *a,const Mask *b) { for(int j=0;j<MASK_WORDS;j++)if(a->a[j]&b->a[j])return 1;return 0; }

static void source(FILE *f) {
    char line[512];
    int nv,nc,r=0;
    if(!fgets(line,sizeof(line),f)||sscanf(line,"p cnf %d %d",&nv,&nc)!=2||nv!=N||nc!=21602)fail("source header");
    while(fgets(line,sizeof(line),f)){
        int v[17],n=0;char *p=line,*q;
        for(;;){long x=strtol(p,&q,10);if(p==q)fail("missing DIMACS terminator");p=q;
            if(!x)break;
            if(n>=17||x< -N||x>N)fail("source literal");
            v[n++]=(int)x;
        }
        if(!n)fail("empty input row");
        for(int i=0;i<n;i++)if((v[i]>0)!=(v[0]>0))fail("source polarity");
        if(v[0]>0){
            if(nr>=POSITIVE_ROWS)fail("positive source count");
            Row *row=&positive[nr++];row->n=n;
            for(int i=0;i<n;i++){int x=v[i]-1;if(i&&row->cells[i-1]>=x)fail("source order");row->cells[i]=x;add(&row->bits,x);}
        } else {
            for(int i=0;i<n;i++)v[i]=-v[i]-1;
            if(n==1)add(&units,v[0]);
            else if(n==2){add(&pair[v[0]],v[1]);add(&pair[v[1]],v[0]);}
            else if(n==3){for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)add(&triple[v[i]][v[j]],v[3-i-j]);}
            else fail("negative source arity");
        }
        r++;
    }
    if(r!=nc||nr!=POSITIVE_ROWS)fail("source inventory");
}

static void paint(Mask *r,Mask *b,int x) {
    if(has(r,x)||has(b,x)||nred==N)fail("nonavailable red");
    join(b,&pair[x]);
    for(int i=0;i<nred;i++)join(b,&triple[x][reds[i]]);
    reds[nred++]=x;add(r,x);
    if(meet(r,b))fail("inconsistent coloring");
}

static void replay(Mask r,Mask b,int depth) {
    int lo=fgetc(tape);
    if(lo==EOF&&frontier&&!ferror(tape)){record_open();return;}
    int hi=fgetc(tape);
    if(lo==EOF||hi==EOF)fail("truncated ordinal");
    int o=lo+256*hi-1;
    if(o<0||o>=nr||meet(&r,&positive[o].bits))fail("invalid or already satisfied ordinal");
    Row *row=&positive[o];
    int branches=0,initial_suffix=suffix_size;if(depth>max_depth)max_depth=depth;
    visits++;
    for(int i=0;i<row->n;i++){
        int x=row->cells[i];
        if(has(&b,x))continue;
        Mask rr=r,bb=b;
        int old=nred;
        paint(&rr,&bb,x);
        if(suffix_size>=N)fail("signed suffix exceeds source board");
        signed_suffix[suffix_size++]=x+1;
        replay(rr,bb,depth+1);
        signed_suffix[suffix_size-1]=-(x+1);
        nred=old;
        add(&b,x);
        branches++;
    }
    suffix_size=initial_suffix;
    if(branches==0)end_conflicts++;else if(branches==1)forced++;else split++;
}

int main(int argc,char **argv) {
    if(argc<4)fail("usage: verify-source original.cnf tape.u16 lit...");
    FILE *formula=fopen(argv[1],"rb");if(!formula)fail("formula open");source(formula);fclose(formula);
    tape=fopen(argv[2],"rb");if(!tape)fail("tape open");
    Mask r={{0}},b=units;
    for(int i=3;i<argc;i++){
        char *end;long x=strtol(argv[i],&end,10);
        if(*end||x==0||x< -N||x>N)fail("signed original guard");
        if(x<0)add(&b,(int)-x-1);
    }
    for(int i=3;i<argc;i++){int x=atoi(argv[i]);if(x>0)paint(&r,&b,x-1);}
    const char *name=getenv("W117_FRONTIER_OUT");
    if(name){frontier=fopen(name,"w");if(!frontier)fail("frontier open");fputc(91,frontier);}
    replay(r,b,0);
    if(frontier){fputc(93,frontier);if(fclose(frontier)!=0)fail("frontier write");}
    if(fgetc(tape)!=EOF||ferror(tape))fail("trailing or unreadable source ordinal");
    fclose(tape);
    printf("{\"nodes\":%llu,\"conflicts\":%llu,\"forced\":%llu,\"branch\":%llu,\"maxdepth\":%d}\n",(unsigned long long)visits,(unsigned long long)end_conflicts,(unsigned long long)forced,(unsigned long long)split,max_depth);
    return 0;
}
