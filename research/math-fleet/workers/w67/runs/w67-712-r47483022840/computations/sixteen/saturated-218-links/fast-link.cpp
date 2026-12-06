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
struct Set{
 std::array<std::uint64_t,8> w{};
 void mark(int i){w[i>>6]|=1ull<<(i&63);}
 bool has(int i)const{return w[i>>6]>>(i&63)&1;}
 int size()const{int s=0;for(auto x:w)s+=std::popcount(x);return s;}
 template<class Fn>void each(Fn f)const{
  for(int j=0;j<8;j++)for(auto t=w[j];t;t&=t-1)f(j*64+std::countr_zero(t));
 }
};
std::array<Set,P> incidence;
struct State{
 std::array<signed char,P> pair{};int no=0,yes=0;Rows omits{};
 Set uncovered,privateOnly,selectedOnce,selectedTwice;
};
int n,edges,want,gap,np,maps[N][N],cap[N];
std::array<Edge,P> edge;
std::array<Rows,N> old;
std::vector<Triple> triangles;
std::uint64_t nodes=0,output=0,total=0;
const char *word;
bool set(State& s,int p,signed char sign){
 if(s.pair[p])return s.pair[p]==sign;
 s.pair[p]=sign;
 if(sign==1){
  for(int j=0;j<8;j++){auto hit=incidence[p].w[j];s.selectedTwice.w[j]|=s.selectedOnce.w[j]&hit;s.selectedOnce.w[j]|=hit;}
  ++s.yes;return s.yes<=want;
 }
 for(int j=0;j<8;j++){auto hit=incidence[p].w[j];s.privateOnly.w[j]=(s.privateOnly.w[j]&~hit)|(s.uncovered.w[j]&hit);s.uncovered.w[j]&=~hit;}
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
  bool ok=true;
  // Two included link pairs of an uncovered ordinary boundary force the third omission.
  for(int j=0;j<8 && ok;j++)for(auto units=s.uncovered.w[j]&s.selectedTwice.w[j];units;units&=units-1){
   int t=64*j+std::countr_zero(units);if(!s.uncovered.has(t))continue;
   int u=-1;for(int p:triangles[t].pairs)if(!s.pair[p])u=p;
   if(u<0 || !set(s,u,-1)){ok=false;break;}
  }
  if(!ok)return;
  // Every omitted pair has at least one private triangle. A unique witness fixes its other pairs.
  for(int p=0;p<np;p++)if(s.pair[p]<0){
   int t=-1;bool many=false;
   for(int j=0;j<8;j++){
    auto q=s.privateOnly.w[j]&incidence[p].w[j];if(!q)continue;
    if(t!=-1 || !std::has_single_bit(q)){many=true;break;}
    t=64*j+std::countr_zero(q);
   }
   if(!many){
    if(t<0)return;
    for(int q:triangles[t].pairs)if(q!=p && !set(s,q,1))return;
   }
  }
  if(s.yes+s.no!=begin)continue;
  int count=s.uncovered.size();
  if(!count){if(s.no==gap)emit(s);return;}
  std::array<int,P> frequency{};
  for(int p=0;p<np;p++)if(!s.pair[p]){
   for(int j=0;j<8;j++)frequency[p]+=std::popcount(s.uncovered.w[j]&incidence[p].w[j]);
  }
  // Greedy packing of uncovered triangles with pair-disjoint available omissions.
  Set pack=s.uncovered;int lower=0;
  for(int j=0;j<8;j++)while(pack.w[j]){
   int t=64*j+std::countr_zero(pack.w[j]);
   if(s.no+(++lower)>gap)return;
   for(int p:triangles[t].pairs)if(!s.pair[p]){
    for(int k=j;k<8;k++)pack.w[k]&=~incidence[p].w[k];
   }
  }
  int best=-1,score=-1;
  s.uncovered.each([&](int t){
   int sc=0;for(int p:triangles[t].pairs)sc+=s.pair[p]?10000:frequency[p];
   if(sc>score){score=sc;best=t;}
  });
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
  incidence={};
  for(int t=0;t<int(triangles.size());++t){
   s.uncovered.mark(t);for(int p:triangles[t].pairs)incidence[p].mark(t);
  }
  for(int i=0;i<n;i++){cap[i]=d[i]+n-1-want;if(cap[i]<0)valid=false;}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
   if(!(old[i][j]>>k&1)&&!(old[i][j]&old[j][k]&old[i][k]))
    for(auto p:{maps[i][j],maps[i][k],maps[j][k]})if(!set(s,p,1))valid=false;
  if(valid)dfs(s);
 }
 std::fprintf(stderr,"parents=%llu nodes=%llu links=%llu\n",(unsigned long long)total,(unsigned long long)nodes,(unsigned long long)output);
}
