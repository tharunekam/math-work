/* Sparse, bounded independent cross-check for GF(2^26) with a 41 MiB working set. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint32_t W;
typedef uint64_t L;
typedef long long Vec __attribute__((vector_size(16)));
enum { Q=1U<<26, M=Q-1, POLY=Q+71, WID=8192, CAP=1U<<21, TBS=1U<<21 };
static W *logs;
static W lower[WID],upper[WID];
typedef struct { W epoch,y,x0,x1; } Entry;
static inline W multiply(W x,W y){
    Vec a={(long long)x,0},b={(long long)y,0};
    L v=(L)__builtin_ia32_pclmulqdq128(a,b,0)[0];
    L h=v>>26;
    v=(v&M)^(h<<6)^(h<<2)^(h<<1)^h;
    h=v>>26;
    return (W)((v&M)^(h<<6)^(h<<2)^(h<<1)^h);
}
static W scalar_mul(W x,W y){
    W r=0;while(y){if(y&1)r^=x;y>>=1;x<<=1;if(x&Q)x^=POLY;}return r;
}
static W scalar_pow(W x,W d){
    W r=1;while(d){if(d&1)r=scalar_mul(r,x);d>>=1;if(d)x=scalar_mul(x,x);}return r;
}
static W eval_log(W l,W d){
    L p=(L)l*d;W t=(W)(p&M)+(W)(p>>26);if(t>=M)t-=M;
    return multiply(lower[t&(WID-1)],upper[t>>13]);
}
static int witness(W d,W y,W x){return (scalar_pow(x,d)^scalar_pow(x^1,d))==y;}
int main(int argc,char **argv){
    if(argc!=5)return 2;
    FILE *in=fopen(argv[1],"r"),*out=fopen(argv[2],"w");
    if(!in||!out)return 3;
    W start=(W)strtoul(argv[3],0,10),end=(W)strtoul(argv[4],0,10);
    if(start>=end||end>39573)return 4;
    fputs("index,exponent,target,x0,x1,x2,pairs_examined\n",out);
    setvbuf(stdout,NULL,_IOLBF,0);
    logs=calloc(CAP,sizeof(W));Entry *tab=calloc(TBS,sizeof(Entry));
    if(!logs||!tab)return 5;
    for(W i=0;i<CAP;i++)logs[i]=M;
    W cur=1;
    for(W i=0;i<M;i++){
        if(cur<CAP){if(logs[cur]!=M)return 6;logs[cur]=i;}
        cur<<=1;if(cur&Q)cur^=POLY;
    }
    if(cur!=1)return 7;
    W a=1,b=1,jump=scalar_pow(2,WID);
    for(W i=0;i<WID;i++){lower[i]=a;upper[i]=b;a=multiply(a,2);b=multiply(b,jump);}
    W found=0,missing=0,d;L work=0;
    for(W i=0;i<end;i++){
        if(fscanf(in,"%u",&d)!=1||!d||d>=M)return 8;
        if(i<start)continue;
        W epoch=i+1,x;
        for(x=0;x<CAP;x+=2){
            W y=x?(eval_log(logs[x],d)^eval_log(logs[x^1],d)):1;
            W k=(y*0x9e3779b1u)>>(32-21);
            int hit=0;
            for(;;k=(k+1)&(TBS-1)){
                Entry *e=tab+k;
                if(e->epoch!=epoch){*e=(Entry){epoch,y,x,Q};break;}
                if(e->y!=y)continue;
                if(e->x1==Q){e->x1=x;break;}
                if(!(e->x0<e->x1&&e->x1<x&&witness(d,y,e->x0)&&witness(d,y,e->x1)&&witness(d,y,x)))return 9;
                fprintf(out,"%u,%u,%u,%u,%u,%u,%u\n",i,d,y,e->x0,e->x1,x,x/2+1);
                ++found;work+=x/2+1;hit=1;break;
            }
            if(hit)break;
        }
        if(x==CAP){fprintf(out,"%u,%u,-1,-1,-1,-1,%u\n",i,d,CAP/2);++missing;work+=CAP/2;}
        if((i-start+1)%128==0){fflush(out);printf("%u checked; %u physical witnesses, %u beyond bounded scan; %llu base pairs\n",i+1,found,missing,(unsigned long long)work);}
    }
    printf("complete: %u physical witnesses, %u beyond scan\n",found,missing);
    fclose(out);fclose(in);return missing?10:0;
}
