/* cc -std=c17 -O2 native-arc-small.c -o arc-small
   arc-small rows.bin arc-clauses.tsv arc-unary.tsv report.tsv partners.bin
   Rebuild the same finite support constraints using one source row's implications
   at a time. The input can be reproduced by prepare-36-arc.py. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N=2187, NR=59984, NS=36, CLAUSES=110000, OCC=500000, DENSE=180000, W=32 };
typedef struct { int n,a[W]; } Clause;
typedef struct {
    int s,id; uint16_t axis[13],shorts[4],secants[24]; int nsec,keys[7];
} Row;
static Row row[NR];
static Clause bank[CLAUSES], rem[CLAUSES];
static int rem_next[CLAUSES],rem_head[DENSE],rem_epoch[DENSE], reject_epoch[DENSE];
static int names[N*N],total_names, clauses, lit_head[DENSE], occ_clause[OCC],occ_link[OCC],occ;
static int seen[CLAUSES], remcount, neg[N], group[NS][5000], groupn[NS];
static int32_t witness[NR][NS];static uint8_t live[NR],drop[NR];
static void die(const char* msg){fprintf(stderr,"%s\n",msg);exit(1);}
static int label(int key){if(key<0||key>=N*N)die("invalid signed coordinate");
    if(!names[key]){if(++total_names==DENSE)die("label bound");names[key]=total_names;}return names[key];}
static int sum(int a,int b){int v=0;for(int m=1;a||b;m*=3){v+=m*((a%3+b%3)%3);a/=3;b/=3;}return v;}
static int projective(int x){return x<neg[x]?x:neg[x];}
static int u16(const unsigned char*p){return p[0]+256*p[1];}
static void put16(FILE*f,int k){fputc(k&255,f);fputc(k>>8,f);}
static int has(const int *a,int n,int x){for(int i=0;i<n;i++)if(a[i]==x)return 1;return 0;}
static int small(const uint16_t *a,int n,int x){for(int i=0;i<n;i++)if(a[i]==x)return 1;return 0;}
static void native(const char* path){
    FILE*f=fopen(path,"rb");if(!f)die("native file");
    for(int i=0;i<NR;i++){
        unsigned char bytes[55];if(fread(bytes,1,55,f)!=55)die("truncated native row");
        Row*r=&row[i];r->s=bytes[0];r->id=u16(bytes+1);if(r->s>=NS||groupn[r->s]>=5000)die("support");
        group[r->s][groupn[r->s]++]=i;
        int z=0,nv=0,count=0,totals[3]={0},least[3]={0};
        for(int j=0;j<13;j++){
            const int a=u16(bytes+3+4*j),t=u16(bytes+5+4*j);r->axis[j]=a;
            if(!t){if(z==4)die("short count");r->shorts[z++]=a;r->keys[count++]=label(a*N);}
            else{
                int h=0;while(h<nv&&totals[h]!=t)h++;
                if(h==nv){if(nv==3)die("long count");totals[nv]=t;least[nv++]=a;}
                if(a<least[h])least[h]=a;
            }
        }
        if(nv!=3||z!=4)die("invalid local partition");
        for(int j=0;j<3;j++)r->keys[count++]=label(least[j]*N+totals[j]);
        int zeros[5]={1,r->shorts[0],r->shorts[1],r->shorts[2],r->shorts[3]};
        for(int a=0;a<5;a++)for(int b=0;b<a;b++)if(zeros[a]!=zeros[b]){
            const int p=projective(sum(zeros[a],zeros[b])),q=projective(sum(zeros[a],neg[zeros[b]]));
            if(!small(r->secants,r->nsec,p))r->secants[r->nsec++]=p;
            if(!small(r->secants,r->nsec,q))r->secants[r->nsec++]=q;
        }
        live[i]=1;for(int j=0;j<NS;j++)witness[i][j]=-1;
    }
    if(fgetc(f)!=EOF)die("unexpected native suffix");fclose(f);
}
static void read_bank(const char* path){
    FILE*f=fopen(path,"r");if(!f)die("clause file");
    int n;while(fscanf(f,"%d",&n)==1){
        if(++clauses==CLAUSES||n<=0||n>W)die("clause width");
        Clause*c=&bank[clauses];c->n=n;
        for(int j=0;j<n;j++){
            int v;if(fscanf(f,"%d",&v)!=1)die("truncated clause");v=label(v);c->a[j]=v;
            if(++occ==OCC)die("occurrence bound");occ_clause[occ]=clauses;occ_link[occ]=lit_head[v];lit_head[v]=occ;
        }
    }fclose(f);
}
/* Compute every nonempty remainder C minus the seven signs of A.
   Any B containing a full remainder contradicts the corresponding original clause. */
static int needs(int i,int epoch){
    Row*r=&row[i];remcount=0;
    for(int h=0;h<7;h++)for(int k=lit_head[r->keys[h]];k;k=occ_link[k]){
        int id=occ_clause[k];if(seen[id]==epoch)continue;seen[id]=epoch;
        Clause*c=&bank[id];int left[W],n=0;
        for(int j=0;j<c->n;j++)if(!has(r->keys,7,c->a[j]))left[n++]=c->a[j];
        if(!n)return 0;
        if(n==1){reject_epoch[left[0]]=epoch;continue;}
        if(n>7)continue;
        Clause*m=&rem[++remcount];m->n=n;memcpy(m->a,left,n*sizeof(int));
        int first=left[0];if(rem_epoch[first]!=epoch){rem_epoch[first]=epoch;rem_head[first]=0;}
        rem_next[remcount]=rem_head[first];rem_head[first]=remcount;
    }
    return 1;
}
static int partner(const Row*a,const Row*b,int epoch){
    int i=0,j=0,one=0;
    while(i<13&&j<13){
        int x=a->axis[i],y=b->axis[j];
        if(x<y)i++;else if(x>y)j++;
        else{if(one||!small(a->shorts,4,x)||!small(b->shorts,4,x))return 0;one=1;i++;j++;}
    }
    for(i=0;i<4;i++)if(small(b->secants,b->nsec,a->shorts[i])||small(a->secants,a->nsec,b->shorts[i]))return 0;
    for(i=0;i<7;i++)if(reject_epoch[b->keys[i]]==epoch)return 0;
    for(i=0;i<7;i++){
        int x=b->keys[i];if(rem_epoch[x]!=epoch)continue;
        for(int m=rem_head[x];m;m=rem_next[m]){
            Clause*c=&rem[m];int fits=1;for(j=1;j<c->n;j++)if(!has(b->keys,7,c->a[j])){fits=0;break;}
            if(fits)return 0;
        }
    }
    return 1;
}
int main(int argc,char**argv){
    if(argc!=6)die("usage: arc-small native clauses unary report witnesses");
    for(int x=1;x<N;x++)neg[x]=(3-x%3)%3+3*neg[x/3];
    native(argv[1]);read_bank(argv[2]);read_bank(argv[3]);
    FILE*log=fopen(argv[4],"w");if(!log)die("report");
    int epoch=0;
    for(int i=0;i<NR;i++)if(!needs(i,++epoch)){live[i]=0;fprintf(log,"unary %d %d\n",row[i].s,row[i].id);}
    fflush(log);
    for(int round=1;;round++){
        memset(drop,0,sizeof(drop));int changes=0;
        for(int i=0;i<NR;i++)if(live[i]){
            int initialized=0;Row*a=&row[i];
            for(int s=0;s<NS;s++){
                int old=witness[i][s];
                if(s==a->s){witness[i][s]=i;continue;}
                if(old>=0&&live[old])continue;
                if(!initialized){if(!needs(i,++epoch))die("inconsistent unary");initialized=1;}
                int found=-1;
                for(int k=0;k<groupn[s];k++){
                    int j=group[s][k];if(live[j]&&partner(a,&row[j],epoch)){found=j;break;}
                }
                witness[i][s]=found;
                if(found<0){fprintf(log,"arc %d %d %d %d\n",round,a->s,a->id,s);drop[i]=1;changes++;break;}
            }
        }
        fflush(log);fprintf(stderr,"round %d removals %d\n",round,changes);
        for(int i=0;i<NR;i++)if(drop[i])live[i]=0;
        if(!changes)break;
    }
    FILE*out=fopen(argv[5],"wb");if(!out)die("partner output");
    for(int i=0;i<NR;i++)if(live[i]){
        fputc(row[i].s,out);put16(out,row[i].id);
        for(int s=0;s<NS;s++){int b=witness[i][s];if(b<0||!live[b])die("missing terminal witness");put16(out,row[b].id);}
    }
    for(int s=0;s<NS;s++){int keep=0;for(int j=0;j<groupn[s];j++)keep+=live[group[s][j]];fprintf(log,"domain %d %d\n",s,keep);}
    fclose(out);fclose(log);return 0;
}
