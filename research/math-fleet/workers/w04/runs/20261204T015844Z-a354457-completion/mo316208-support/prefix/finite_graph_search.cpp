// Bounded finite witness search for MO316208, n=129..257.
// Builds on w09's archived graph_search.cpp and the integer-weight graph
// method described by @romius (2026-11-30). No all-n claim is made.
// Every emitted path must be replayed independently with exact fractions.
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <set>
#include <unordered_map>
#include <vector>
using i64 = int64_t;
constexpr int MAXN=512;
using Mask=std::bitset<MAXN>;
struct Graph {
  int n=0; i64 d=0;
  std::array<Mask,MAXN> adj;
  std::array<std::array<i64,MAXN>,MAXN> w{};
  std::array<int,MAXN> degree{};
  bool build(int size,i64 den) {
    n=size; d=den; int total=0,leaves=0;
    for(int x=0;x<n;x++) {
      adj[x].reset();
      for(int y=0;y<n;y++) if(x!=y) {
        i64 diff=i64(x-y)*(x+y+2);
        if(d%diff==0) {adj[x].set(y);w[x][y]=d/diff;}
      }
      degree[x]=adj[x].count(); total+=degree[x];
      if(!degree[x] || (degree[x]==1 && ++leaves>2))return false;
    }
    return total>=4*n;
  }
};
struct Move {int l,r; i64 delta;};
struct Search {
  Graph g;
  std::mt19937_64 rng;
  std::vector<int> a;
  uint64_t rotations=0,walks=0;
  std::chrono::steady_clock::time_point deadline;
  bool expired(){return std::chrono::steady_clock::now()>=deadline;}
  bool hamilton() {
    int n=g.n; Mask unseen;for(int i=0;i<n;i++)unseen.set(i);
    a.clear(); int start=int(rng()%n);
    for(int i=0;i<n;i++)if(g.degree[i]==1)start=i;
    a.push_back(start);unseen.reset(start);
    int stuck=0;
    for(int step=0;step<20*n*n;step++) {
      if((step&4095)==0 && expired())return false;
      if(a.size()==size_t(n))return true;
      Mask next=g.adj[a.back()]&unseen;
      if(next.any()) {
        int chosen=-1,best=MAXN+1;
        std::vector<int> choices;
        for(int x=next._Find_first();x<n;x=next._Find_next(x))choices.push_back(x);
        std::shuffle(choices.begin(),choices.end(),rng);
        for(int x:choices) {
          int deg=(g.adj[x]&unseen).count();
          if(deg<best && (deg>0 || unseen.count()==1)){best=deg;chosen=x;}
        }
        if(chosen>=0) {a.push_back(chosen);unseen.reset(chosen);stuck=0;continue;}
      }
      std::vector<int> pivots;
      for(int i=0;i+2<int(a.size());i++)if(g.adj[a.back()][a[i]])pivots.push_back(i);
      if(pivots.empty() || ++stuck>8*n)break;
      int pivot=pivots[rng()%pivots.size()];
      std::reverse(a.begin()+pivot+1,a.end()); rotations++;
      if((rng()&15)==0)std::reverse(a.begin(),a.end());
    }
    return false;
  }
  bool walk(int steps) {
    int n=g.n; std::vector<i64> prefix(n);std::vector<int> pos(n);
    for(int step=0;step<steps;step++) {
      if((step&15)==0 && expired())return false;
      walks++;prefix[0]=0;pos[a[0]]=0;
      for(int k=1;k<n;k++){pos[a[k]]=k;prefix[k]=prefix[k-1]+g.w[a[k-1]][a[k]];}
      i64 total=prefix[n-1];if(!total)return true;
      std::vector<Move> moves;
      for(int i=0;i<n-1;i++) {
        Mask choices;
        if(i)choices=g.adj[a[i-1]];
        else for(int v=0;v<n;v++)choices.set(v);
        for(int v=choices._Find_first();v<n;v=choices._Find_next(v)) {
          int j=pos[v]; if(j<=i || (i==0 && j==n-1))continue;
          if(j<n-1 && !g.adj[a[i]][a[j+1]])continue;
          i64 delta=-2*(prefix[j]-prefix[i]);
          if(i)delta+=g.w[a[i-1]][a[j]]-g.w[a[i-1]][a[i]];
          if(j<n-1)delta+=g.w[a[i]][a[j+1]]-g.w[a[j]][a[j+1]];
          if(total+delta==0){std::reverse(a.begin()+i,a.begin()+j+1);return true;}
          moves.push_back({i,j,delta});
        }
      }
      if(moves.empty())return false;
      // Exact two-move solve, only for separated intervals so deltas add.
      std::vector<std::vector<int>> byend(n),bystart(n);
      for(int k=0;k<int(moves.size());k++){byend[moves[k].r].push_back(k);bystart[moves[k].l].push_back(k);}
      std::unordered_map<i64,int> earlier;
      for(int l=0;l<n;l++) {
        if(l>=2)for(int k:byend[l-2])earlier[moves[k].delta]=k;
        for(int k:bystart[l]) {
          auto it=earlier.find(-total-moves[k].delta);
          if(it==earlier.end())continue;
          auto u=moves[it->second],v=moves[k];
          std::reverse(a.begin()+u.l,a.begin()+u.r+1);
          std::reverse(a.begin()+v.l,a.begin()+v.r+1);return true;
        }
      }
      int selected=rng()%moves.size();
      int samples=(rng()%5==0)?int(moves.size()):4;
      for(int k=0;k<samples;k++) {
        int j=samples==int(moves.size())?k:int(rng()%moves.size());
        if(std::abs(total+moves[j].delta)<std::abs(total+moves[selected].delta))selected=j;
      }
      auto m=moves[selected];std::reverse(a.begin()+m.l,a.begin()+m.r+1);
    }
    return false;
  }
};
int main(int argc,char**argv) {
  if(argc<3)return 64;
  int n=std::atoi(argv[1]),seconds=std::atoi(argv[2]);
  uint64_t seed=argc>3?std::strtoull(argv[3],nullptr,10):1;
  if(n<2 || n>MAXN || seconds<1)return 64;
  static Search s;s.rng.seed(seed+137*n);
  s.deadline=std::chrono::steady_clock::now()+std::chrono::seconds(seconds);
  std::set<i64> all;
  for(i64 a=1;a<=2048;a*=2)for(i64 b=1;b<=729;b*=3)
  for(i64 c=1;c<=125;c*=5)for(i64 d=1;d<=49;d*=7)
  for(i64 e:{1,11,13,17,19,23,29,31,11*13}) {
    i64 den=a*b*c*d*e;
    if(den<=200000000 && den>=n*8)all.insert(den);
  }
  std::vector<i64> ds;
  for(i64 d:all) {
    if(s.expired())break;
    if(s.g.build(n,d))ds.push_back(d);
    if(ds.size()>=400)break;
  }
  std::fprintf(stderr,"n=%d usable_denominators=%zu seed=%llu\n",n,ds.size(),(unsigned long long)seed);
  if(ds.empty())return 2;
  uint64_t attempts=0;
  while(!s.expired()) {
    size_t k=attempts<ds.size()?attempts:std::min(s.rng()%ds.size(),s.rng()%ds.size());
    s.g.build(n,ds[k]);attempts++;
    for(int h=0;h<12 && !s.expired();h++)if(s.hamilton() && s.walk(400)) {
      i64 sum=0;Mask labels;bool ok=true;
      for(int i=0;i<n;i++) {
        int x=s.a[i];if(x<0||x>=n||labels[x])ok=false;labels.set(x);
        if(i){if(!s.g.adj[s.a[i-1]][x])ok=false;sum+=s.g.w[s.a[i-1]][x];}
      }
      if(!ok || sum!=0){std::fprintf(stderr,"BUG: bad candidate\n");return 70;}
      std::printf("{\"n\":%d,\"denominator\":%lld,\"seed\":%llu,\"attempts\":%llu,\"walks\":%llu,\"path\":[",n,(long long)s.g.d,(unsigned long long)seed,(unsigned long long)attempts,(unsigned long long)s.walks);
      for(int i=0;i<n;i++)std::printf("%s%d",i?",":"",s.a[i]+1);
      std::puts("]}");return 0;
    }
  }
  std::fprintf(stderr,"UNKNOWN n=%d attempts=%llu rotations=%llu walks=%llu\n",n,(unsigned long long)attempts,(unsigned long long)s.rotations,(unsigned long long)s.walks);
  return 1;
}
