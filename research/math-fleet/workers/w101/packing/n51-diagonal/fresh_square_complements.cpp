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

// Enumerate a single fresh square, optionally one older/fresh disjoint square,
// and a square-area unassigned inventory of at most 'cap' labels from a prefix.
#include <cmath>
#include <map>

int main(int argc,char**argv){
  if(argc!=6)return 2;
  const auto old=readMasks(argv[1]),all=readMasks(argv[2]);
  int low=std::stoi(argv[3]),high=std::stoi(argv[4]),cap=std::stoi(argv[5]);
  if(low<1||high>126||low>high||cap>64)return 2;
  struct Row{Mask mask;int side,card,max;bool fresh;};
  std::vector<Row> rows;
  for(Mask m:all){
    int area=0,card=0,max=0;
    forLabels(m,[&](unsigned k){area+=k*(k+1);++card;max=k;});
    int s=static_cast<int>(std::sqrt(area));
    if(s*s!=area||s<=0)throw std::runtime_error("invalid square inventory area");
    rows.push_back({m,s,card,max,!std::binary_search(old.begin(),old.end(),m)});
  }
  for(int n=low;n<=high;++n){
    int area=n*(n+1)*(n+2)/3;
    if(area%4)continue;
    Mask full=(Mask{1}<<n)-1;
    std::map<int,std::vector<size_t>> groups;
    for(size_t i=0;i<rows.size()&&rows[i].mask<=full;++i)groups[rows[i].side].push_back(i);
    std::unordered_set<Mask,Hash> residuals;
    for(const auto& [s1,ids]:groups){
      int remain=area-s1*s1;
      std::vector<std::pair<int,const std::vector<size_t>*>> partners;
      for(auto const& [s2,others]:groups){
        if(s2*s2>=remain)break;
        int want=remain-s2*s2,side=static_cast<int>(std::sqrt(want));
        if(side*side==want)partners.emplace_back(side,&others);
      }
      int single=remain>0?static_cast<int>(std::sqrt(remain)):0;
      for(auto i:ids){
        const auto& a=rows[i];if(!a.fresh)continue;
        auto emit=[&](const Mask b,int s,int card){
          auto rem=full^a.mask^b;
          if(card<1||card>cap||!residuals.insert(rem).second)return;
          bool complete=std::binary_search(all.begin(),all.end(),rem);
          std::cout<<n<<" "<<hexMask(rem)<<" "<<s<<" "<<card<<" "<<hexMask(a.mask)<<" "<<hexMask(b)<<" "<<(complete?"WITNESS":"candidate")<<'\n';
        };
        if(single>0&&single*single==remain)emit(0,single,n-a.card);
        for(const auto& [s,js]:partners)for(auto j:*js){
          const auto& b=rows[j];
          if(!(b.mask&a.mask))emit(b.mask,s,n-a.card-b.card);
        }
      }
    }
    std::cout<<std::flush;
  }
}
