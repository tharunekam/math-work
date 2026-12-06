/* Independent description: finalize one vertex's entire remaining neighbourhood
at a time. All pairs throughout unprocessed vertices are either undecided or
forbidden by a completed vertex. This is different from binary-edge unit
propagation. For a first vertex of minimum degree d, all old vertices must
end with link degree at least d minus their old degree. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAX 16
static const int finite_cap[] = {0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275};
typedef uint16_t Bits;
extern void start_maps(int n,const char* childfile,const char* destination);
extern void prepare_root(int n,const char* old,int u);
extern int root_representative(unsigned opts);
extern uint64_t expanded(int seed,const char* old,const uint16_t* link);
extern void finish_maps(void);
extern void check_map(int seed,const char* source,const uint16_t* link);
static const char *input_bits;
static int parent_line=-1, localSymmetry;
static int n,want,lower[MAX],choose[MAX+1][MAX+1],stop_after_first;
static Bits base[MAX][MAX],all,forced[MAX];
static int pairLower[MAX][MAX];
static uint64_t pairPrunes,trianglePrunes;

static uint64_t nodes,leaves,solutions,limit;
static int stopped;
typedef struct { Bits future,allowed[MAX],links[MAX]; int used; } State;
static inline int count(Bits x){return __builtin_popcount((unsigned)x);}
static inline int first(Bits x){return __builtin_ctz((unsigned)x);}
static inline int max2(int a,int b){return a>b?a:b;}
static inline int min2(int a,int b){return a<b?a:b;}
static void visit(const State *s){
 if(stopped || (stop_after_first && solutions))return;
 if(++nodes>limit){stopped=1;return;}
 int left=want-s->used;
 if(!s->future){
  if(left==0){
   /* Each absent link pair needs a tetrahedron witness through its endpoints
      and an old common link neighbour. */
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
     if(!(s->links[i]&(1u<<j)) && !(base[i][j]&s->links[i]&s->links[j]))return;
   if(localSymmetry)solutions+=expanded(parent_line,input_bits,s->links);else{check_map(parent_line,input_bits,s->links);solutions++;}}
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
  if(ub[i]+ub[j]-maxOverlap<pairLower[i][j]){pairPrunes++;return;}
  loNow[i]=max2(loNow[i],pairLower[i][j]+selected-ub[j]);
  loNow[j]=max2(loNow[j],pairLower[i][j]+selected-ub[i]);
 }
 for(Bits m=s->future;m;m&=m-1){
  int i=first(m),lo=max2(0,loNow[i]-current[i]);
  if(forced[i]&s->future&~s->allowed[i])return;
  /* mandatory edges are fixed below */
  int possible=count(s->allowed[i]&s->future);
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
 int best=-1,bmin=0,bmax=0,width=100000;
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
 if(root)prepare_root(n,input_bits,best);
 Bits must=forced[best]&remaining,freeEdges=avail&~must,subset=freeEdges;
 for(;;subset=(subset-1)&freeEdges){
  Bits opts=subset|must;
  int k=count(opts);
  if(k>=bmin&&k<=bmax&&(!root||root_representative(opts))){
   State next=*s;next.future=remaining;next.used+=k;
   for(Bits lefts=opts;lefts;lefts&=lefts-1){
    int i=first(lefts);next.links[i]|=1u<<best;next.links[best]|=1u<<i;
    next.allowed[i]&=~(base[best][i]&opts);
   }
   visit(&next);
   if(stopped||(stop_after_first&&solutions))return;
  }
  if(subset==0)break;
 }
}
int main(int argc,char**argv){
 if(argc!=7)return 1;
 n=atoi(argv[1]); int target=atoi(argv[2]);limit=strtoull(argv[3],0,10);stop_after_first=0;start_maps(n,argv[5],argv[6]);
 if(n<5||n>15)return 2;all=(1u<<n)-1;
 for(int i=0;i<=MAX;i++){choose[i][0]=choose[i][i]=1;for(int j=1;j<i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];}
 FILE *fp=fopen(argv[4],"r");if(!fp)return 3;
 char line[1024];long parents=0;
 while(fgets(line,sizeof(line),fp)){
  line[strcspn(line,"\r\n")]='\0';if(!line[0])continue;input_bits=line;parent_line++;
  if(strlen(line)!=(size_t)n*(n-1)*(n-2)/6)return 4;
  int old=0,deg[MAX]={0},at=0;memset(base,0,sizeof(base));
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,at++){
   if(line[at]=='0')continue;if(line[at]!='1')return 5;
   old++;deg[i]++;deg[j]++;deg[k]++;
   base[i][j]|=1u<<k;base[j][i]|=1u<<k;base[i][k]|=1u<<j;
   base[k][i]|=1u<<j;base[j][k]|=1u<<i;base[k][j]|=1u<<i;
  }
  if((n+1)*old<(n-2)*target||old>target)continue;
  want=target-old;State start={0}; start.future=all;
  for(int i=0;i<n;i++){lower[i]=max2(0,want-deg[i]);start.allowed[i]=all&~(1u<<i);}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)pairLower[i][j]=(n>=6)?target-deg[i]-deg[j]+count(base[i][j])-finite_cap[n-1]:0;
  memset(forced,0,sizeof(forced));
  /* A parent nonedge with no old fourth-vertex witness needs the
     inserted vertex as its witness; that forces all three link pairs. */
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
   if((base[i][j]>>k&1) || (base[i][j]&base[i][k]&base[j][k]))continue;
   forced[i]|=(1u<<j)|(1u<<k);forced[j]|=(1u<<i)|(1u<<k);forced[k]|=(1u<<i)|(1u<<j);
  }
  localSymmetry=0; /* enumerate every labelled lift directly */
  parents++;uint64_t from=nodes,before=solutions;visit(&start);
  if(n==12 && parents<=4)fprintf(stderr,"parent=%d e=%d nodes=%llu links=%llu finished=%d\n",parent_line,old,(unsigned long long)(nodes-from),(unsigned long long)(solutions-before),!stopped);

  if(stopped)break;
 }
 fprintf(stderr,"n=%d target=%d parents=%ld nodes=%llu pruned=%llu links=%llu complete=%d\n",n+1,target,parents,(unsigned long long)nodes,(unsigned long long)leaves,(unsigned long long)solutions,!stopped);
 fprintf(stderr,"pair_prunes=%llu triangle_prunes=%llu\n",(unsigned long long)pairPrunes,(unsigned long long)trianglePrunes);
 finish_maps();
 return stopped?9:0;
}
