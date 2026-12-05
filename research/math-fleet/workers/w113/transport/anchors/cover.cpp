#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <utility>
#include <vector>
using I = long long;
constexpr int N = 13, ALL = 8191, POLICIES = 8192 * 14;
const std::array<std::pair<int,int>,28> edges = {{{0,2},{0,3},{1,3},{1,4},{2,4},{0,5},{0,8},{1,5},{1,8},{2,6},{2,9},{3,6},{3,9},{4,7},{4,10},{5,6},{6,7},{7,8},{8,9},{9,10},{5,10},{5,11},{7,11},{9,11},{11,12},{6,12},{8,12},{10,12}}};
int main() {
  std::array<int,N> adj{};
  for(auto [i,j]:edges){adj[i]|=1<<j;adj[j]|=1<<i;}
  std::vector<std::string> paths;
  std::vector<std::vector<int>> covers(POLICIES), perpoint;
  std::vector<std::array<I,3>> best;
  std::string path;
  while(std::cin>>path){
    std::array<I,N> cap{};
    I half=0;
    for(I &c:cap){std::cin>>c;half+=c;c*=2;}
    assert(half>0 && half<=1000000);
    int idx=paths.size();paths.push_back(path);perpoint.emplace_back();
    std::array<I,8192> mass{},cost{};
    std::array<I,3> opt={std::numeric_limits<I>::max(),0,0};
    auto add=[&](int mask,int pivot,I energy){
        int policy=mask*14+pivot;
        if(energy<opt[0])opt={energy,mask,pivot};
        if(25*energy<=4*half*half){covers[policy].push_back(idx);perpoint.back().push_back(policy);}
    };
    for(int mask=0;mask<=ALL;mask++){
      if(mask){
        int i=__builtin_ctz(mask),rest=mask&(mask-1);
        mass[mask]=mass[rest]+cap[i];
        cost[mask]=cost[rest]+2*cap[i]*mass[rest&adj[i]];
      }
      I spare=half-mass[mask];
      if(spare==0){ add(mask,13,cost[mask]); continue; }
      if(spare<0) continue;
      for(int avail=ALL^mask;avail;avail&=avail-1){
        int j=__builtin_ctz(avail);
        if(spare>=cap[j])continue;
        add(mask,j,cost[mask]+2*spare*mass[mask&adj[j]]);
      }
    }
    if(perpoint.back().empty()) {std::cerr<<"No witness for "<<path<<"\n";return 1;}
    best.push_back(opt);
  }
  std::vector<int> owner(paths.size(),-1),remaining(POLICIES),chosen;
  for(int p=0;p<POLICIES;p++)remaining[p]=covers[p].size();
  while(true){
    int p=std::max_element(remaining.begin(),remaining.end())-remaining.begin();
    if(remaining[p]==0)break;
    chosen.push_back(p);
    for(int x:covers[p]) if(owner[x]<0){
      owner[x]=p;
      for(int t:perpoint[x])remaining[t]--;
    }
  }
  for(size_t idx=0;idx<paths.size();idx++){
    assert(owner[idx]>=0);
    std::cout<<paths[idx]<<" "<<owner[idx]/14<<" "<<owner[idx]%14<<" "<<best[idx][0]<<" "<<best[idx][1]<<" "<<best[idx][2]<<"\n";
  }
  std::cerr<<"Cases "<<paths.size()<<" common policy templates "<<chosen.size()<<"\n";
}
