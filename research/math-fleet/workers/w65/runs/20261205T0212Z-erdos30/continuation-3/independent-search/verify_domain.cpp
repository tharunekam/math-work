// Independent inclusion search for the exact fixed q=13 four-chart maxima.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
constexpr int V=168,N=144;
using M=bitset<N>;
const array<int,13> D{1,3,6,7,24,60,82,97,107,123,131,142,162};
const array<int,4> starts{109,28,0,40},phases{64,76,141,72};
struct Study {
  array<array<M,4>,V> support{};
  vector<int> units;
  array<int,V> group{};
  uint64_t common=0,independent=0,commonPools=0,independentPools=0;
  bool exists(const vector<int>& pool,int pos,int goal,vector<int>& chosen,M used) {
    if(!goal)return true;
    for(int i=pos;i+goal<=(int)pool.size();i++){
      M delta;bool ok=true;
      for(int x:chosen){int d=pool[i]-x;if(used[d]){ok=false;break;}delta[d]=1;}
      if(!ok)continue;
      chosen.push_back(pool[i]);
      if(exists(pool,i+1,goal-1,chosen,used|delta))return true;
      chosen.pop_back();
    }
    return false;
  }
  void init() {
    map<vector<int>,int> labels;
    for(int u=1;u<V;u++)if(gcd(u,V)==1){
      units.push_back(u);
      vector<int> key;
      for(int s:{-1,+1})for(int y:D){
        vector<int> shape;
        for(int x:D)shape.push_back((V*V+s*u*(x-y))%V);
        sort(shape.begin(),shape.end());
        if(key.empty()||shape<key)key=shape;
      }
      auto [it,fresh]=labels.emplace(key,labels.size());group[u]=it->second;
      for(int j=0;j<4;j++)for(int x=starts[j];x<N && x<starts[j]+36;x++){
        for(int d:D)if(x%V==(u*d+phases[j])%V){support[u][j][x]=1;break;}
      }
    }
    assert(labels.size()==12 && units.size()==48);
  }
  void lower(const array<int,4>& unit,const vector<int>& xs,bool require_one){
    M pool,dist;
    for(int j=0;j<4;j++){pool|=support[unit[j]][j];if(require_one)assert(group[unit[j]]==group[unit[0]]);}
    for(size_t i=0;i<xs.size();i++){
      assert(pool[xs[i]]);
      for(size_t j=0;j<i;j++){
        int d=xs[i]-xs[j];assert(d>0&&!dist[d]);dist[d]=1;
      }
    }
    assert(dist.count()==xs.size()*(xs.size()-1)/2);
  }
  void run(){
    lower({103,5,5,163},{4,11,28,40,46,59,67,113,117,118,133,143},true);
    lower({71,145,121,97},{0,9,28,32,40,46,53,70,73,75,109,124,125,135},false);
    for(int a:units)for(int b:units)for(int c:units)for(int d:units){
      bool same=group[a]==group[b]&&group[b]==group[c]&&group[c]==group[d];
      independent++;common+=same;
      M s=support[a][0]|support[b][1]|support[c][2]|support[d][3];
      int goal=same?13:15;
      if((int)s.count()<goal)continue;
      if(same)commonPools++;else independentPools++;
      vector<int> pool,chosen;
      for(int x=0;x<N;x++)if(s[x])pool.push_back(x);
      assert(!exists(pool,0,goal,chosen,M()));
    }
    cout<<"{\"common_raw_tuples\":"<<common<<",\"independent_raw_tuples\":"<<independent
        <<",\"common_13_feasibility_subproblems\":"<<commonPools
        <<",\"other_15_feasibility_subproblems\":"<<independentPools
        <<",\"common_maximum\":12,\"independent_maximum\":14}"<<endl;
  }
};
int main(){Study s;s.init();s.run();}
