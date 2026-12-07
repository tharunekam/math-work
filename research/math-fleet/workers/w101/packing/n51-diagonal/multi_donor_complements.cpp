// Exhaust complete prefixes of a delta-coded square catalogue through N=126.
// Build: c++ -std=c++20 -O3 catalogue_prefix_cover.cpp -o cover
// Run:   ./cover square-inventories-661564.delta 39 126
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Mask = unsigned __int128;
using Id = uint32_t;

struct Hash {
  size_t operator()(Mask m) const {
    auto a = static_cast<uint64_t>(m);
    auto b = static_cast<uint64_t>(m >> 64);
    return a ^ (b + 0x9e3779b97f4a7c15ULL + (a << 6) + (a >> 2));
  }
};

std::vector<Mask> readMasks(const char *path) {
  std::ifstream input(path, std::ios::binary);
  if (!input) throw std::runtime_error("cannot open catalogue");
  std::vector<Mask> masks;
  Mask previous=0, delta=0;
  unsigned shift=0;
  for (int byte; (byte=input.get())!=EOF;) {
    if (shift>=126)
      throw std::runtime_error("mask outside 126 labels");
    delta |= Mask(byte&127) << shift;
    if (byte&128) { shift+=7; continue; }
    if (!delta || previous+delta<=previous || (previous+delta)>>126)
      throw std::runtime_error("invalid catalogue delta");
    previous+=delta;
    masks.push_back(previous);
    delta=0; shift=0;
  }
  if (shift || masks.empty()) throw std::runtime_error("incomplete catalogue");
  return masks;
}

std::string hexMask(Mask m) {
  const std::string digits="0123456789abcdef";
  std::string result;
  do { result.push_back(digits[static_cast<unsigned>(m&15)]); m>>=4; } while (m);
  std::reverse(result.begin(),result.end());
  return result;
}

template <typename F>
void forLabels(Mask value,F operation) {
  for (unsigned part=0;part<2;++part) {
    uint64_t word=static_cast<uint64_t>(value>>(64*part));
    while (word) {
      auto bit=std::countr_zero(word);
      operation(64*part+bit+1);
      word&=word-1;
    }
  }
}

// Search for a complete prefix with several explicit donor squares and one
// square-area residual. Each disjoint donor set is visited once in index order.
#include <cmath>
class ResidualSearch {
  struct Board{Mask m;int area,card,max;};
  std::vector<Board> boards;
  const int tagBits=14;
  std::vector<std::vector<Id>> buckets;
  std::vector<int> sums,squares;
  std::vector<Id> chosen;
  std::unordered_set<Mask,Hash> seen[127];
  int maxN,maxCount,maxDepth,minDepth;uint64_t nodes=0;
  void visit(Mask used,int area,int count,Id first,int maxLabel){
    ++nodes;
    if(static_cast<int>(chosen.size())>=minDepth){
      for(int n=std::max({39,maxLabel,count+1});n<=std::min(maxN,count+maxCount);++n){
        if(sums[n]%4)continue;
        int residualArea=sums[n]-area;
        if(residualArea<=0||squares[residualArea]==0)continue;
        Mask rem=((Mask{1}<<n)-1)^used;
        if(!seen[n].insert(rem).second)continue;
        std::cout<<n<<" "<<hexMask(rem)<<" "<<squares[residualArea]<<" "<<n-count;
        for(Id j:chosen)std::cout<<" "<<hexMask(boards[j].m);
        std::cout<<std::endl;
      }
    }
    if(static_cast<int>(chosen.size())>=maxDepth)return;
    unsigned available=(~static_cast<unsigned>(used))&((1<<tagBits)-1);
    for(unsigned key=available;;key=(key-1)&available){
      auto &ids=buckets[key];
      for(auto p=std::lower_bound(ids.begin(),ids.end(),first);p!=ids.end();++p){
        Id j=*p;auto& b=boards[j];
        if(b.m&used || count+b.card>=maxN)continue;
        chosen.push_back(j);visit(used|b.m,area+b.area,count+b.card,j+1,std::max(maxLabel,b.max));chosen.pop_back();
      }
      if(!key)break;
    }
  }
public:
  ResidualSearch(const std::vector<Mask>& ms,int N,int cap,int dep,int mind):maxN(N),maxCount(cap),maxDepth(dep),minDepth(mind){
    buckets.resize(1<<tagBits);sums.resize(N+1);
    for(int i=0;i<=N;++i)sums[i]=i*(i+1)*(i+2)/3;
    squares.resize(sums[N]+1);
    for(int s=2;s*s<=sums[N];s+=2)squares[s*s]=s;
    for(Mask m:ms){
      if(m>>N)break;
      int a=0,k=0,high=0;
      forLabels(m,[&](int i){a+=i*(i+1);++k;high=i;});
      buckets[static_cast<unsigned>(m)&((1<<tagBits)-1)].push_back(boards.size());
      boards.push_back({m,a,k,high});
    }
  }
  void solve(){visit(0,0,0,0,0);std::cerr<<"donors "<<boards.size()<<" nodes "<<nodes<<" unique outputs ";size_t n=0;for(const auto& s:seen)n+=s.size();std::cerr<<n<<std::endl;}
};
int main(int argc,char**argv){
  if(argc!=6)return 2;
  int n=std::stoi(argv[2]),cap=std::stoi(argv[3]),dep=std::stoi(argv[4]),mind=std::stoi(argv[5]);
  if(n<39||n>126||cap<1||dep<1||mind<1||dep<mind)return 2;
  ResidualSearch(readMasks(argv[1]),n,cap,dep,mind).solve();
}
