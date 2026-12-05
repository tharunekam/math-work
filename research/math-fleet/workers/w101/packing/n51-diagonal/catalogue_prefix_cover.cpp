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

class PrefixSearch {
 public:
  explicit PrefixSearch(std::vector<Mask> values): masks(std::move(values)) {
    std::array<size_t,127> counts{};
    for (Mask m:masks) forLabels(m,[&](unsigned k){++counts[k];});
    for (unsigned k=1;k<=126;++k) columns[k].reserve(counts[k]);
    for (Id id=0;id<masks.size();++id)
      forLabels(masks[id],[&](unsigned k){columns[k].push_back(id);});
  }

  void run(unsigned n) {
    full=(Mask(1)<<n)-1;
    limit=static_cast<Id>(std::upper_bound(masks.begin(),masks.end(),full)-masks.begin());
    order.resize(n);
    std::iota(order.begin(),order.end(),1);
    for (unsigned k:order)
      ends[k]=std::lower_bound(columns[k].begin(),columns[k].end(),limit)-columns[k].begin();
    std::stable_sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return ends[a]<ends[b];});
    dead.clear(); trail.clear(); nodes=0; tested=0;
    const bool solved=visit(full,true);
    if (solved) {
      Mask covered=0;
      if (trail.size()<2) throw std::runtime_error("fewer than two tilesets");
      for (Mask m:trail) {
        if ((covered&m)||!std::binary_search(masks.begin(),masks.end(),m))
          throw std::runtime_error("invalid overlap or unknown square");
        covered|=m;
      }
      if (covered!=full) throw std::runtime_error("incomplete witness");
    }
    std::cout<<n<<" "<<limit<<" "<<nodes<<" "<<tested<<" "
             <<(solved?"WITNESS":"EXHAUSTED");
    for (Mask m:trail) std::cout<<" "<<hexMask(m);
    std::cout<<std::endl;
  }

 private:
  bool visit(Mask need,bool root) {
    ++nodes;
    if (!need) return true;
    if (!root && std::binary_search(masks.begin(),masks.begin()+limit,need)) {
      trail.push_back(need);
      return true;
    }
    if (dead.contains(need)) return false;
    const Mask used=full^need;
    std::vector<Id> best;
    for (unsigned k:order) {
      if (!(need&(Mask(1)<<(k-1)))) continue;
      std::vector<Id> options;
      const auto &column=columns[k];
      for (size_t i=0;i<ends[k];++i) {
        const Id j=column[i]; ++tested;
        if ((masks[j]&used) || (root&&masks[j]==full)) continue;
        options.push_back(j);
        if (!best.empty()&&options.size()>=best.size()) break;
      }
      if (options.empty()) { dead.insert(need);return false; }
      if (best.empty()||options.size()<best.size()) best=std::move(options);
      if (root||best.size()==1) break;
    }
    for (Id j:best) {
      trail.push_back(masks[j]);
      if (visit(need^masks[j],false)) return true;
      trail.pop_back();
    }
    dead.insert(need);
    return false;
  }

  std::vector<Mask> masks,trail;
  std::array<std::vector<Id>,127> columns;
  std::array<size_t,127> ends{};
  std::vector<unsigned> order;
  std::unordered_set<Mask,Hash> dead;
  Mask full=0;
  Id limit=0;
  uint64_t nodes=0,tested=0;
};

int main(int argc,char **argv) {
  if (argc!=4) throw std::runtime_error("usage: cover CATALOGUE LOW HIGH");
  const int low=std::stoi(argv[2]), high=std::stoi(argv[3]);
  if (low<1 || high>126 || low>high) throw std::runtime_error("invalid bounds");
  PrefixSearch search(readMasks(argv[1]));
  for (int n=low;n<=high;++n) {
    if ((n*(n+1)*(n+2)/3)%4) continue;
    search.run(n);
  }
}
