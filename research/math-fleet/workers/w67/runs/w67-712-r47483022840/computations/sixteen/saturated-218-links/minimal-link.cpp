// Enumerate saturated link extensions by branching on the first missing pair
// of an uncovered old triangle. A chosen omission needs a private old triangle.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
constexpr int N=16,P=120;
using Mask=unsigned;
using Rows=std::array<Mask,N>;
struct Edge{int i,j;};
struct Triple{std::array<int,3> pairs;};
struct State{std::array<signed char,P> pair{};int no=0,yes=0;Rows omits{};};
int n,edges,want,gap,np,maps[N][N],cap[N];
std::array<Edge,P> edge;
std::array<Rows,N> old;
std::vector<Triple> triangles;
std::uint64_t nodes=0,output=0,total=0;
const char *word;
bool set(State& s,int p,signed char sign){
 if(s.pair[p])return s.pair[p]==sign;
 s.pair[p]=sign;
 if(sign==1){++s.yes;return s.yes<=want;}
 ++s.no;auto [i,j]=edge[p];s.omits[i]|=1u<<j;s.omits[j]|=1u<<i;
 return s.no<=gap && std::popcount(s.omits[i])<=cap[i] && std::popcount(s.omits[j])<=cap[j];
}
void emit(const State& s){
 ++output;int at=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  int len=n-j-1;std::fwrite(word+at,1,len,stdout);at+=len;
  std::putchar(s.pair[maps[i][j]]==-1?'0':'1');
 }
 std::putchar('\n');
}
void dfs(State s){
 ++nodes;
 for(;;){
  if(s.no>gap || s.yes>want)return;
  int begin=s.yes+s.no;
  for(int i=0;i<n;i++)if(std::popcount(s.omits[i])==cap[i]){
   for(int j=0;j<n;j++)if(i!=j && !s.pair[maps[i][j]])if(!set(s,maps[i][j],1))return;
  }
  if(s.no==gap || s.yes==want){
   signed char sign=s.no==gap?1:-1;
   for(int p=0;p<np;p++)if(!s.pair[p]&&!set(s,p,sign))return;
  }
  std::array<int,P> witness{},last{},frequency{};
  int best=-1,minfree=4,bestscore=-1,uncovered=0;
  for(int t=0;t<int(triangles.size());++t){
   auto pairs=triangles[t].pairs;int omitted=0,unknown=0,omit=-1,lastfree=-1;
   for(int p:pairs){
    if(s.pair[p]==-1){++omitted;omit=p;}
    if(!s.pair[p]){++unknown;lastfree=p;}
   }
   if(omitted==1){++witness[omit];last[omit]=t;}
   if(omitted)continue;
   if(!unknown)return;
   if(unknown==1){if(!set(s,lastfree,-1))return;break;}
   ++uncovered;for(int p:pairs)if(!s.pair[p])++frequency[p];
   int f=0;for(int p:pairs)f+=frequency[p];
   if(unknown<minfree || (unknown==minfree && f>bestscore)){minfree=unknown;best=t;bestscore=f;}
  }
  if(s.yes+s.no!=begin)continue;
  for(int p=0;p<np;p++)if(s.pair[p]<0){
   if(!witness[p])return;
   if(witness[p]==1)for(int q:triangles[last[p]].pairs)if(q!=p && !set(s,q,1))return;
  }
  if(s.yes+s.no!=begin)continue;
  if(!uncovered){if(s.no==gap)emit(s);return;}
  // A greedily chosen set of pair-disjoint uncovered requirements consumes one omission each.
  std::array<bool,P> used{};int lower=0;
  for(auto t:triangles){
   bool available=true;
   for(int p:t.pairs)if(s.pair[p]<0 || (!s.pair[p]&&used[p])){available=false;break;}
   if(available){++lower;for(int p:t.pairs)if(!s.pair[p])used[p]=true;}
  }
  if(s.no+lower>gap)return;
  auto order=triangles[best].pairs;
  std::sort(order.begin(),order.end(),[&](int a,int b){return frequency[a]>frequency[b];});
  for(int p:order)if(!s.pair[p]){
   State branch=s;if(set(branch,p,-1))dfs(branch);
   if(!set(s,p,1))break;
  }
  return;
 }
}
int main(int argc,char**argv){
 if(argc!=4)return 2;n=std::atoi(argv[1]);int target=std::atoi(argv[2]);if(n<3||n>15)return 2;
 std::FILE *in=std::fopen(argv[3],"r");if(!in)return 3;char line[1024];np=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){edge[np]={i,j};maps[i][j]=maps[j][i]=np++;}
 while(std::fgets(line,sizeof(line),in)){
  line[std::strcspn(line,"\r\n")]=0;if(!*line)continue;word=line;old={};edges=0;triangles.clear();
  std::array<int,N>d{};int at=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,at++)if(line[at]=='1'){
   ++edges;++d[i];++d[j];++d[k];triangles.push_back({{maps[i][j],maps[i][k],maps[j][k]}});
   old[i][j]|=1u<<k;old[j][i]|=1u<<k;old[i][k]|=1u<<j;old[k][i]|=1u<<j;old[j][k]|=1u<<i;old[k][j]|=1u<<i;
  }
  if(int(std::strlen(line))!=at)return 4;
  ++total;want=target-edges;gap=np-want;State s;bool valid=true;
  for(int i=0;i<n;i++){cap[i]=d[i]+n-1-want;if(cap[i]<0)valid=false;}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
   if(!(old[i][j]>>k&1)&&!(old[i][j]&old[j][k]&old[i][k]))
    for(auto p:{maps[i][j],maps[i][k],maps[j][k]})if(!set(s,p,1))valid=false;
  if(valid)dfs(s);
 }
 std::fprintf(stderr,"parents=%llu nodes=%llu links=%llu\n",(unsigned long long)total,(unsigned long long)nodes,(unsigned long long)output);
}
