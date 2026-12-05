#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

struct Clause {
  std::array<int,17> lit{};
  int n;
};
struct Case {
  int first, difference;
  std::vector<int> force;
};

int main(int argc,char**argv) {
  if(argc!=2) return 3;
  std::vector<Clause> rows;
  std::array<std::vector<int>,557> negative;
  auto add=[&](const std::vector<int>& lits) {
    Clause row{}; row.n=(int)lits.size();
    for(int j=0;j<row.n;j++) {row.lit[j]=lits[j];negative[278-lits[j]].push_back((int)rows.size());}
    rows.push_back(row);
  };
  for(int d=1;d<=138;d++) for(int a=0;a+2*d<278;a++)
    add({-(a+1),-(a+d+1),-(a+2*d+1)});
  for(int d=1;d<=17;d++) for(int a=0;a+16*d<278;a++) {
    std::vector<int> row;for(int j=0;j<17;j++)row.push_back(a+1+j*d);add(row);
  }
  const int original=rows.size();
  for(int d=1;d<=139;d++) add({-(279-2*d),-(279-d)});
  auto cases=[&](bool right) {
    std::vector<Case> all;
    for(int p=right?2:0;p<17;p++)for(int d=1;d<=17;d++)if(p%d+16*d<278) {
      auto coordinate=[&](int n){return 1+(right?277-n:n);};
      std::vector<int> force={coordinate(p)};
      for(int i=0;i<p;i++)force.push_back(-coordinate(i));
      for(int i=0;i<17;i++)if(p%d+i*d!=p)force.push_back(-coordinate(p%d+i*d));
      std::sort(force.begin(),force.end());force.erase(std::unique(force.begin(),force.end()),force.end());
      all.push_back({p,d,force});
    }
    return all;
  };
  auto left=cases(false),right=cases(true);
  std::ofstream raw(argv[1],std::ios::binary);
  const char magic[]="W117RAYS01";raw.write(magic,10);
  auto write=[&](uint16_t v){raw.put(v&255);raw.put(v>>8);};
  unsigned long long counts[4]={0,0,0,0},redLeaf=0,blueLeaf=0,pairLeaf=0,totalSteps=0;
  std::vector<int> queue;queue.reserve(278);
  std::vector<std::pair<int,int>> proof;
  for(auto& l:left)for(auto& r:right) {
    std::array<signed char,279> state{};queue.clear();proof.clear();
    int contradiction=-1;
    auto mark=[&](int s) {
      int sign=s>0?1:-1,idx=std::abs(s);int prev=state[idx];
      if(prev!=0) return prev==sign;
      state[idx]=sign;queue.push_back(s);return true;
    };
    for(int s:l.force)if(!mark(s))contradiction=-2;
    for(int s:r.force)if(!mark(s))contradiction=-2;
    for(size_t k=0;k<queue.size()&&contradiction==-1;k++) {
      for(int id:negative[278+queue[k]]) {
        auto& row=rows[id];int unassigned=0,last=0;bool satisfied=false;
        for(int i=0;i<row.n;i++) {
          int v=row.lit[i],z=state[std::abs(v)];
          if(z==0) {if(++unassigned==2)break;last=v;}
          else if((v>0)==(z>0)) {satisfied=true;break;}
        }
        if(satisfied || unassigned>1)continue;
        if(unassigned==0) {contradiction=id;break;}
        if(!mark(last))std::abort();
        proof.emplace_back(id,last);
      }
    }
    unsigned kind=contradiction==-2?1:contradiction==-1?0:proof.empty()?2:3;
    counts[kind]++;
    if(contradiction>=0) {
      if(contradiction<19182)redLeaf++; else if(contradiction<original)blueLeaf++; else pairLeaf++;
    }
    if(contradiction== -1)continue;
    totalSteps+=proof.size();
    write(l.first);write(l.difference);write(r.first);write(r.difference);
    write(contradiction==-2?65535:contradiction);write(proof.size());
    for(auto& step:proof){write(step.first);write(step.second+278);}
  }
  std::cout<<"{\"left\":"<<left.size()<<",\"right\":"<<right.size()<<",\"total\":"<<left.size()*right.size()
    <<",\"originalClauses\":"<<original<<",\"progressionOrBlockingClauses\":"<<rows.size()
    <<",\"open\":"<<counts[0]<<",\"contradictoryColorUnits\":"<<counts[1]<<",\"immediateClause\":"<<counts[2]
    <<",\"unitPropagatedClause\":"<<counts[3]<<",\"derivedUnitsStored\":"<<totalSteps<<",\"redGeometricLeaves\":"<<redLeaf
    <<",\"blueGeometricLeaves\":"<<blueLeaf<<",\"blockingPairLeaves\":"<<pairLeaf<<"}\n";
}
