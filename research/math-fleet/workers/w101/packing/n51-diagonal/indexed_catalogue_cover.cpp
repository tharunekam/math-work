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


#include <sstream>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <limits>
#if defined(__BMI2__)
#include <immintrin.h>
#endif

constexpr unsigned feature_count=14;
constexpr unsigned key_count=1u<<feature_count;

struct BucketIndex {
  std::array<unsigned,feature_count> labels{};
  uint64_t low_bits=0, high_bits=0;
  unsigned low_count=0;
  std::vector<Id> offsets, group_ids, submask_counts;
  unsigned key(Mask m) const {
#if defined(__BMI2__)
    return static_cast<unsigned>(_pext_u64(static_cast<uint64_t>(m),low_bits)
      | (_pext_u64(static_cast<uint64_t>(m>>64),high_bits)<<low_count));
#else
    unsigned result=0;
    for(unsigned j=0;j<feature_count;j++) if(m&(Mask(1)<<(labels[j]-1))) result|=1u<<j;
    return result;
#endif
  }
  void build(const std::vector<Mask>& masks,const std::vector<Id>& col,unsigned anchor){
    if(col.size()<128)return;
    std::array<Id,127> counts{};
    for(Id id:col)forLabels(masks[id],[&](unsigned k){++counts[k];});
    std::vector<unsigned> rank;
    for(unsigned k=1;k<=126;k++)if(k!=anchor)rank.push_back(k);
    std::stable_sort(rank.begin(),rank.end(),[&](unsigned a,unsigned b){
      // Membership bits near half frequency partition the row list.
      const auto half=static_cast<long long>(col.size());
      return std::abs(2LL*counts[a]-half)<std::abs(2LL*counts[b]-half);
    });
    std::copy_n(rank.begin(),feature_count,labels.begin());std::sort(labels.begin(),labels.end());
    for(unsigned k:labels){if(k<=64)low_bits|=uint64_t(1)<<(k-1);else high_bits|=uint64_t(1)<<(k-65);}
    low_count=std::popcount(low_bits);
    offsets.assign(key_count+1,0);
    for(Id id:col)++offsets[key(masks[id])+1];
    std::partial_sum(offsets.begin(),offsets.end(),offsets.begin());
    auto cursors=offsets;group_ids.resize(col.size());
    for(Id id:col)group_ids[cursors[key(masks[id])]++]=id;
    submask_counts.resize(key_count);
    for(unsigned j=0;j<key_count;j++)submask_counts[j]=offsets[j+1]-offsets[j];
    for(unsigned b=1;b<key_count;b*=2)
      for(unsigned j=0;j<key_count;j++)if(j&b)submask_counts[j]+=submask_counts[j^b];
  }
};

class IndexedCover {
 public:
  explicit IndexedCover(std::vector<Mask> source):masks(std::move(source)){
    for(Id id=0;id<masks.size();id++)forLabels(masks[id],[&](unsigned k){cols[k].push_back(id);});
    for(unsigned k=1;k<=126;k++)indices[k].build(masks,cols[k],k);
  }
  void run(unsigned n,unsigned seconds) {
    runTarget((Mask(1)<<n)-1,seconds,std::to_string(n),true);
  }
  void runTarget(Mask target,unsigned seconds,const std::string& label,bool requireTwo) {
    full=target;
    limit=std::upper_bound(masks.begin(),masks.end(),full)-masks.begin();
    for(unsigned k=1;k<=126;k++)ends[k]=std::lower_bound(cols[k].begin(),cols[k].end(),limit)-cols[k].begin();
    nodes=tests=0; stopped=false;trail.clear();dead.clear();
    const auto t=std::chrono::steady_clock::now();
    deadline=t+std::chrono::seconds(seconds);
    const bool success=visit(full,requireTwo);
    if(success){
      Mask used=0;
      if(requireTwo&&trail.size()<2)throw std::runtime_error("trivial cover");
      for(Mask m:trail){if((used&m)||!std::binary_search(masks.begin(),masks.end(),m))throw std::runtime_error("bad cover");used|=m;}
      if(used!=full)throw std::runtime_error("missing pieces");
    }
    std::cout<<label<<" "<<limit<<" "<<nodes<<" "<<tests<<" "
       <<(success?"WITNESS":stopped?"TIMELIMIT":"EXHAUSTED");
    for(Mask m:trail)std::cout<<" "<<hexMask(m);std::cout<<std::endl;
  }
 private:
  struct Priority{unsigned k,key;Id upper;};
  std::vector<Mask> masks,trail;
  std::array<std::vector<Id>,127>cols;
  std::array<BucketIndex,127>indices;
  std::array<Id,127>ends{};
  std::unordered_set<Mask,Hash>dead;
  Id limit=0;Mask full=0;uint64_t nodes=0,tests=0;bool stopped=false;
  std::chrono::steady_clock::time_point deadline;
  bool visit(Mask need,bool root){
    if((++nodes%128==1)&&std::chrono::steady_clock::now()>=deadline){stopped=true;return false;}
    if(!need)return true;
    if(!root&&std::binary_search(masks.begin(),masks.begin()+limit,need)){trail.push_back(need);return true;}
    if(dead.contains(need))return false;
    std::vector<Priority> scores;
    forLabels(need,[&](unsigned k){
      const auto& idx=indices[k];const unsigned key=idx.key(need);
      scores.push_back({k,key,(idx.submask_counts.empty()?ends[k]:std::min(ends[k],idx.submask_counts[key]))});
    });
    std::sort(scores.begin(),scores.end(),[](auto a,auto b){return a.upper<b.upper;});
    if(!scores.front().upper){dead.insert(need);return false;}
    std::vector<Id> best;
    for(size_t r=0;r<scores.size();r++){
      auto [k,key,upper]=scores[r];const auto& idx=indices[k];
      std::vector<Id> options;
      auto test=[&](Id id){
        ++tests;Mask m=masks[id];
        if(!(m&~need)&&(!root||m!=full))options.push_back(id);
        return !best.empty()&&options.size()>=best.size();
      };
      if(idx.submask_counts.empty() || ends[k] <= idx.submask_counts[key]+(1u<<std::popcount(key))){
        for(Id i=0;i<ends[k];i++)if(test(cols[k][i]))break;
      }else{
        bool enough=false;unsigned sub=key;
        while(true){
          for(Id j=idx.offsets[sub];j<idx.offsets[sub+1];j++){
            const Id id=idx.group_ids[j];if(id>=limit)break;
            if(test(id)){enough=true;break;}
          }
          if(enough||!sub)break;sub=(sub-1)&key;
        }
      }
      if(options.empty()){dead.insert(need);return false;}
      if(best.empty()||options.size()<best.size())best=std::move(options);
      if(root||best.size()==1||r>=7)break;
    }
    for(Id id:best){trail.push_back(masks[id]);if(visit(need^masks[id],false))return true;trail.pop_back();if(stopped)return false;}
    dead.insert(need);return false;
  }
};

int main(int argc,char**argv){
  if(argc!=5&&argc!=6)throw std::runtime_error("usage: indexed_cover masks.delta lo hi per_prefix_seconds [existing.log]");
  if(std::string(argv[2])=="--targets"){
    if(argc!=5)throw std::runtime_error("usage: indexed_cover masks.delta --targets file per_target_seconds");
    const int seconds=std::stoi(argv[4]);
    if(seconds<1)throw std::runtime_error("invalid target time limit");
    std::ifstream input(argv[3]);if(!input)throw std::runtime_error("missing target list");
    IndexedCover search(readMasks(argv[1]));
    std::string label,hex;
    while(input>>label>>hex){
      if(hex.empty()||hex.size()>32)throw std::runtime_error("invalid target mask");
      Mask target=0;
      for(char c:hex){
        const unsigned digit=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:16;
        if(digit>15)throw std::runtime_error("invalid target digit");
        target=target*16+digit;
      }
      if(target>>126)throw std::runtime_error("target exceeds 126 labels");
      search.runTarget(target,seconds,label,false);
    }
    return 0;
  }
  const int low=std::stoi(argv[2]),high=std::stoi(argv[3]),seconds=std::stoi(argv[4]);
  if(low<1||high>126||low>high||seconds<1)throw std::runtime_error("invalid arguments");
  std::unordered_set<int> done;
  if(argc==6){
    std::ifstream earlier(argv[5]);if(!earlier)throw std::runtime_error("missing earlier log");std::string line;
    while(std::getline(earlier,line)){std::istringstream fields(line);int n;uint64_t limit,nodes,tests;std::string state;
      if(fields>>n>>limit>>nodes>>tests>>state && state=="EXHAUSTED")done.insert(n);}
  }
  IndexedCover search(readMasks(argv[1]));
  for(int n=low;n<=high;n++)if(!(n*(n+1)*(n+2)/3%4)&&!done.contains(n))search.run(n,seconds);
}
