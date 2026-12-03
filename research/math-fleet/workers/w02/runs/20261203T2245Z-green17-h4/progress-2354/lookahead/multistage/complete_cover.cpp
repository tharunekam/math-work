// Enumerate small red sets covering one of the blue AP17s that meet a fixed
// suffix-blue cell. Each new branch explains one as-yet-uncovered AP element.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using Mask=unsigned;
using Key=std::uint64_t;
constexpr int N=279,X=278,FULL=(1<<17)-1;
struct Pair{int x,y;};
struct Enumerator{
  int budget,anchor,d;std::array<int,N> idx;
  std::vector<int> seed;
  std::array<bool,N> chosen{},allowed{};
  std::array<std::vector<Pair>,17> pairs;
  std::array<std::array<Mask,N>,N> cov{};
  std::unordered_set<Key> seen;
  unsigned long long states=0,patterns=0;
  Key key()const{std::vector<int> s=seed;std::sort(s.begin(),s.end());Key k=0;for(int x:s)k=(k<<9)|(x+1);return k;}
  bool ok(int x,int y)const{
    if(x==y||!allowed[x]||!allowed[y])return false;
    for(int a:seed){
      if(!(a==x||a==y)&&((a+x==2*y)||(x+y==2*a)||(a+y==2*x)))return false;
      for(int b:seed)if(a<b){
        if(!chosen[x]&&(a+b==2*x||a+x==2*b||b+x==2*a))return false;
        if(!chosen[y]&&(a+b==2*y||a+y==2*b||b+y==2*a))return false;
      }
    }
    return true;
  }
  void dfs(Mask mask){
    if(states>15000000)throw std::length_error("bounded per-target state budget");
    if(!seen.insert(key()).second)return;++states;
    if(mask==FULL){++patterns;std::cout<<anchor<<" "<<d<<" |";for(int x:seed)if(x!=X)std::cout<<" "<<x;std::cout<<"\n";return;}
    int free=budget+1-int(seed.size());
    if(free==0)return;
    int j=std::countr_zero((~mask)&FULL);
    for(auto [x,y]:pairs[j]){
      int added=(!chosen[x])+(!chosen[y]);
      if(!added||added>free||!ok(x,y))continue;
      Mask next=mask|cov[x][y];
      for(int a:seed)next|=cov[x][a]|cov[y][a];
      if(added==free&&next!=FULL)continue; // Cannot complete if no red slots remain.
      bool ax=!chosen[x],ay=!chosen[y];
      if(ax){chosen[x]=true;seed.push_back(x);}if(ay){chosen[y]=true;seed.push_back(y);}
      dfs(next);
      if(ay){chosen[y]=false;seed.pop_back();}if(ax){chosen[x]=false;seed.pop_back();}
    }
  }
  Enumerator(int b,int a,int step):budget(b),anchor(a),d(step){
    idx.fill(-1);allowed.fill(true);Mask start=0;
    for(int j=0;j<17;++j){
      int v=a+j*d;idx[v]=j;allowed[v]=false;
      if(v==277||v==276)start|=1u<<j;
    }
    allowed[276]=allowed[277]=false;
    for(int x=0;x<N;++x)for(int y=x+1;y<N;++y){
      if(!allowed[x]||!allowed[y])continue;
      for(int z : {2*x-y,2*y-x,((x+y)%2==0?(x+y)/2:-1)})if(z>=0&&z<N&&idx[z]>=0){
        int j=idx[z];pairs[j].push_back({x,y});cov[x][y]|=1u<<j;cov[y][x]|=1u<<j;
      }
    }
    seed.push_back(X);chosen[X]=true;dfs(start);
  }
};
int main(int argc,char**argv){
 int k=std::stoi(argv[1]);std::unordered_set<int> visited;
 unsigned long long states=0,patterns=0;
 for(int d=(argc>2?std::stoi(argv[2]):1);d<=(argc>3?std::stoi(argv[3]):17);++d)for(int a=0;a+16*d<278;++a){
   visited.insert(a*100+d);
   Enumerator e(k,a,d);states+=e.states;patterns+=e.patterns;
 }
 std::cerr<<"relative_to_endpoint k="<<k<<" targets="<<visited.size()<<" states="<<states<<" found="<<patterns<<"\n";
}
