/* Independent description: finalize one vertex's entire remaining neighbourhood
at a time. All pairs throughout unprocessed vertices are either undecided or
forbidden by a completed vertex. This is different from binary-edge unit
propagation. For a first vertex of minimum degree d, all old vertices must
end with link degree at least d minus their old degree. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAX 19
static const int finite_cap[] = {0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486};
static uint16_t subset_edges[1u<<18];
typedef uint32_t Bits;
static FILE *targets;
static int old_vertices, parent_edges, target_edges, old_degree_floor, pair_delete_cap;
static void check_map(int seed,const char *source,const uint32_t *link){
 (void)source;
 unsigned char row[22]={ (unsigned char)seed, (unsigned char)(seed>>8) };
 int jj=0;for(int i=0;i<old_vertices;i++)for(int j=i+1;j<old_vertices;j++,jj++){if((link[i]>>j)&1)row[2+jj/8]|=1u<<(jj%8);}
 size_t width=2+(jj+7)/8;
 if(fwrite(row,1,width,targets)!=width){perror("writing link");exit(8);}
}
static const char *input_bits;
static int parent_line=-1, localSymmetry;
static int n,want,lower[MAX],choose[MAX+1][MAX+1],stop_after_first;
static Bits base[MAX][MAX],all;
static int pairLower[MAX][MAX];
static uint64_t pairPrunes,trianglePrunes;

static uint64_t nodes,leaves,solutions,limit;
static int stopped;
typedef struct { Bits future,allowed[MAX],links[MAX]; int used; } State;
static inline int count(Bits x){return __builtin_popcount((unsigned)x);}
static inline int first(Bits x){return __builtin_ctz((unsigned)x);}
static inline int max2(int a,int b){return a>b?a:b;}
static inline int min2(int a,int b){return a<b?a:b;}

/* Retain the lexicographically least legal link from every automorphism orbit.
   For each transposition preserving the old family compare its two switched
   neighbourhood rows in increasing order of their third vertex. At an
   undecided earlier position later coordinates cannot yet certify rejection. */
static int tn,ta[MAX*MAX],tb[MAX*MAX];static uint64_t symprunes;
static void prepare_twins(void){
 tn=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int same=1;
 for(int k=0;k<n&&same;k++)if(k!=i&&k!=j)for(int l=k+1;l<n;l++)if(l!=i&&l!=j)
 if(((base[i][k]>>l)&1)!=((base[j][k]>>l)&1)){same=0;break;}
 if(same){ta[tn]=i;tb[tn++]=j;}
 }}
static int initial_order_defect(const State*s){
 for(int t=0;t<tn;t++){int i=ta[t],j=tb[t];Bits loI=s->links[i],loJ=s->links[j];
 Bits a=(s->future&(1u<<i))?s->allowed[i]&s->future:0;
 Bits b=(s->future&(1u<<j))?s->allowed[j]&s->future:0;
 Bits mask=all^(1u<<i)^(1u<<j),relevant=((loI^loJ)|a|b)&mask;
 if(!relevant)continue;Bits k=relevant&-relevant;
 if((loI&k)&&!(loJ&k)&&!(b&k))return 1;
 }return 0;}
static void visit(const State *s){
 if(stopped || (stop_after_first && solutions))return;
 if(++nodes>limit){stopped=1;return;} if(initial_order_defect(s)){symprunes++;return;}
 int left=want-s->used;
 int f=count(s->future);
 if(f+1<(int)(sizeof(finite_cap)/sizeof(finite_cap[0])) && left+subset_edges[s->future]>finite_cap[f+1])return;
 if(!s->future){
  if(left==0){check_map(parent_line,input_bits,s->links);solutions++;}
  return;
 }
 int min_required=0,max_available=0,loNow[MAX]={0},current[MAX]={0},ub[MAX]={0};
 int usePair=(n>=6); /* Removing two old vertices leaves n-1 vertices. */
 for(int i=0;i<n;i++){
  current[i]=count(s->links[i]);loNow[i]=lower[i];
  ub[i]=current[i]+((s->future&(1u<<i))?count(s->allowed[i]&s->future):0);
 }
 if(usePair)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  int selected=(s->links[i]>>j)&1;
  int maxOverlap=selected||((s->future&(1u<<i))&&(s->future&(1u<<j))&&(s->allowed[i]&(1u<<j)));
  int needPair=pairLower[i][j];
  if((s->future&(1u<<i))&&(s->future&(1u<<j))){
   int induced=left+subset_edges[s->future^(1u<<i)^(1u<<j)]-finite_cap[f-1];
   needPair=max2(needPair,induced+current[i]+current[j]);
  }
  if(ub[i]+ub[j]-maxOverlap<needPair){pairPrunes++;return;}
  loNow[i]=max2(loNow[i],needPair+selected-ub[j]);
  loNow[j]=max2(loNow[j],needPair+selected-ub[i]);
 }
 for(Bits m=s->future;m;m&=m-1){
  int i=first(m),lo=max2(0,loNow[i]-current[i]);
  int possible=count(s->allowed[i]&s->future);
  int local=left+subset_edges[s->future^(1u<<i)]-finite_cap[f];
  loNow[i]=max2(loNow[i],current[i]+local); lo=max2(0,loNow[i]-current[i]);
  if(lo>possible){leaves++;return;}
  min_required+=lo;max_available+=possible;
 }
 if(2*left<min_required || 2*left>max_available){leaves++;return;}
 /* A set of pair-disjoint forbidden residual triangles requires distinct omissions.
    Each selected triangle is an old edge, all three pairs still available. */
 int budget=max_available/2-left;
 if(budget>=0 && budget<(count(s->future)*(count(s->future)-1))/6) {
  Bits available[MAX];for(int i=0;i<n;i++)available[i]=s->allowed[i]&s->future;
  for(Bits rows=s->future;rows;rows&=rows-1){
   int i=first(rows);Bits js=available[i]&~((1u<<(i+1))-1);
   for(;js;js&=js-1){
    int j=first(js);if(!(available[i]&(1u<<j)))continue;
    Bits ks=available[i]&available[j]&base[i][j]&~((1u<<(j+1))-1);
    if(!ks)continue; int k=first(ks);
    if(--budget<0){trianglePrunes++;return;}
    available[i]&=~((1u<<j)|(1u<<k));available[j]&=~((1u<<i)|(1u<<k));
    available[k]&=~((1u<<i)|(1u<<j));
   }
  }
 }
 int best=-1,bmin=0,bmax=0,width=2147483647;
 for(Bits m=s->future;m;m&=m-1){
  int i=first(m),own=max2(0,loNow[i]-current[i]);
  int possible=count(s->allowed[i]&s->future);
  int low=max2(own,left-(max_available/2-possible));
  int high=min2(possible,min2(left,2*left-min_required+own));
  if(low>high){leaves++;return;}
  int ways=0;for(int c=low;c<=high;c++)ways+=choose[possible][c];
  if(ways<width){width=ways;best=i;bmin=low;bmax=high;}
 }
 Bits remaining=s->future&~(1u<<best),avail=s->allowed[best]&remaining;
 int root=localSymmetry && s->future==all;
 
 Bits opts=avail;
 for(;;opts=(opts-1)&avail){
  int k=count(opts);
  if(k>=bmin&&k<=bmax){
   State next=*s;next.future=remaining;next.used+=k;
   for(Bits lefts=opts;lefts;lefts&=lefts-1){
    int i=first(lefts);next.links[i]|=1u<<best;next.links[best]|=1u<<i;
    next.allowed[i]&=~(base[best][i]&opts);
   }
   visit(&next);
   if(stopped||(stop_after_first&&solutions))return;
  }
  if(opts==0)break;
 }
}
int main(int argc,char**argv){
 if(argc!=9)return 1;old_vertices=atoi(argv[4]);parent_edges=atoi(argv[5]);target_edges=atoi(argv[6]);old_degree_floor=atoi(argv[7]);pair_delete_cap=atoi(argv[8]);if(old_vertices<5||old_vertices>18||parent_edges>=target_edges)return 11;targets=fopen(argv[3],"wb");if(!targets)return 9; n=old_vertices; all=(1u<<n)-1;want=target_edges-parent_edges;stop_after_first=0;limit=strtoull(argv[2],0,10);
 for(int i=0;i<=MAX;i++){choose[i][0]=choose[i][i]=1;for(int j=1;j<i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];}
 FILE *fp=fopen(argv[1],"r");if(!fp)return 3;char b[1024];int seed;
 while(fscanf(fp,"%d %1023s",&seed,b)==2){
  if(strlen(b)!=(size_t)(n*(n-1)*(n-2)/6))return 4;int deg[MAX]={0},idx=0,old=0;memset(base,0,sizeof(base));input_bits=b;parent_line=seed;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,idx++){
   if(b[idx]=='0')continue;if(b[idx]!='1')return 5;deg[i]++;deg[j]++;deg[k]++;old++;
   base[i][j]|=1u<<k;base[j][i]|=1u<<k;base[i][k]|=1u<<j;base[k][i]|=1u<<j;base[j][k]|=1u<<i;base[k][j]|=1u<<i;
  }
  if(old!=parent_edges)return 6;prepare_twins();symprunes=0;nodes=leaves=solutions=pairPrunes=trianglePrunes=0;stopped=0;State s={0};s.future=all;
  for(int i=0;i<n;i++){lower[i]=max2(0,old_degree_floor-deg[i]);s.allowed[i]=all&~(1u<<i);for(int j=0;j<n;j++)pairLower[i][j]=target_edges-deg[i]-deg[j]+count(base[i][j])-pair_delete_cap;}
  subset_edges[0]=0;
  for(Bits m=1;m<=all;m++){
   int a=first(m);Bits rest=m&(m-1);int twice=0;
   for(Bits z=rest;z;z&=z-1)twice+=count(base[a][first(z)]&rest);
   subset_edges[m]=subset_edges[rest]+twice/2;
  }
  visit(&s);fprintf(stderr,"row=%d transpositions=%d symmetry_prunes=%llu\n",seed,tn,(unsigned long long)symprunes);printf("{\"row\":%d,\"nodes\":%llu,\"positives\":%llu,\"complete\":%s,\"pair_prunes\":%llu,\"triangle_prunes\":%llu}\n",seed,(unsigned long long)nodes,(unsigned long long)solutions,stopped?"false":"true",(unsigned long long)pairPrunes,(unsigned long long)trianglePrunes);fflush(stdout);
 }
 fclose(fp);if(fclose(targets))return 10;return 0;
}
