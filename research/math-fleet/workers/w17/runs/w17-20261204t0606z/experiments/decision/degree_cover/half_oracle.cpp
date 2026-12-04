// Integer fixed-capacity witness oracle. Vertex capacities scaled by D=1000.
#include <cstdint>
#include <cstdio>
#include <algorithm>
constexpr int n=16,full=65535;
constexpr int N[n]={2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136};
int main(){
 int D,cap[n],m[65536];
 int64_t e[65536];
 while(scanf("%d",&D)==1){
  for(int &a:cap)if(scanf("%d",&a)!=1)return 1;
  int bi=0,bv=-1,res=0;int64_t best=INT64_MAX;
  m[0]=e[0]=0;
  for(int i=0;i<=full;i++){
   if(i){int r=i&(i-1),v=__builtin_ctz((unsigned)i);m[i]=m[r]+cap[v];e[i]=e[r]+2LL*cap[v]*m[r&N[v]];}
   int t=D/2-m[i];if(t<0||e[i]>=best)continue;
   for(int a=full^i;a;a&=a-1){
    int p=__builtin_ctz((unsigned)a);if(cap[p]<t)continue;
    int64_t q=e[i]+2LL*t*m[N[p]&i];
    if(q<best){bi=i;bv=p;res=t;best=q;}
   }
  }
  if(bv<0){puts("none");fflush(stdout);continue;}
  printf("%lld",(long long)best);
  for(int v=0;v<n;v++)printf(" %d",bi>>v&1?cap[v]:v==bv?res:0);puts("");fflush(stdout);
 }
}
