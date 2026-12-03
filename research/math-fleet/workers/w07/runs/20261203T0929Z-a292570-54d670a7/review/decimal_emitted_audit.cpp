#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using Digits = std::array<unsigned, 10>;
using Bits = std::array<uint64_t, 28>;
struct Row { Digits partner, incoming, outgoing, result; unsigned overflow; };
static void require(bool b, const char* m) { if (!b) throw std::runtime_error(m); }
static uint64_t number(const Digits& d) { uint64_t n=0; for(auto a:d) n=10*n+a; return n; }
static unsigned decimalSet(uint64_t n) { unsigned s=0; do {s|=1u<<(n%10);n/=10;} while(n); return s; }
static void intersect(Bits& a, const Bits& b) { for(unsigned k=0;k<a.size();++k) a[k]&=b[k]; }
int main(int argc,char**argv) {
  require(argc==3,"usage: audit templates.txt emitted-mask-words.txt");
  std::ifstream in(argv[1]); require(bool(in),"open templates");
  std::vector<Row> rows; uint64_t code;
  constexpr unsigned fact[10]={1,1,2,6,24,120,720,5040,40320,362880};
  std::array<Bits,10> starts{},finishes{};
  std::array<std::array<Bits,10>,10> edges{};
  while(in>>code) {
    Row r{}; auto rank=code/1024; unsigned ci=code%1024;
    require(rank<3628800,"invalid rank");
    std::vector<unsigned> unused{0,1,2,3,4,5,6,7,8,9};
    int delta=0;unsigned set=0;
    for(unsigned d=0;d<10;++d) {
      unsigned k=rank/fact[9-d]; rank%=fact[9-d];
      require(k<unused.size(),"bad unranking");
      r.partner[d]=unused[k];unused.erase(unused.begin()+k);
      r.incoming[d]=(ci>>d)&1;
      unsigned v=d+r.partner[d]+r.incoming[d];
      r.outgoing[d]=v/10;r.result[d]=v%10;
      delta+=int(r.outgoing[d])-int(r.incoming[d]);
      set|=1u<<r.result[d];
    }
    require(delta==0 || delta==1,"bad total carry"); r.overflow=delta;
    if(r.overflow)set|=2;
    require(set==1023,"template output misses digit");
    unsigned i=rows.size(),block=i/64,bit=i%64;
    require(block<28,"mask capacity");uint64_t b=uint64_t(1)<<bit;
    for(unsigned d=0;d<10;++d) {
      if(!r.incoming[d])starts[d][block]|=b;
      if(d && r.partner[d] && r.outgoing[d]==r.overflow && (r.overflow || r.result[d]))
        finishes[d][block]|=b;
      for(unsigned e=0;e<10;++e)
        if(r.outgoing[d]==r.incoming[e])edges[d][e][block]|=b;
    }
    rows.push_back(r);
  }
  require(rows.size()==1784,"unexpected row count");
  std::ifstream supplied(argv[2]);require(bool(supplied),"open emitted masks");
  auto loadMask=[&](Bits& safe) {
    Bits actual{};
    for(unsigned k=0;k<actual.size();++k) {
      require(bool(supplied>>actual[k]),"truncated emitted mask");
      require((actual[k]&~safe[k])==0,"emitted mask is semantically unsafe");
    }
    safe=actual;
  };
  for(auto& m:starts)loadMask(m);
  for(auto& m:finishes)loadMask(m);
  for(auto& row:edges)for(auto& m:row)loadMask(m);
  uint64_t trailing;require(!(supplied>>trailing),"unexpected emitted mask words");
  Digits ds{0,1,2,3,4,5,6,7,8,9};
  uint64_t checked=0,ten=0,eleven=0;unsigned minimum=1784;
  std::vector<bool> used(rows.size());
  do {
    if(!ds[0])continue;
    Bits eligible=starts[ds[9]];
    for(int j=8;j>=0;--j)intersect(eligible,edges[ds[j+1]][ds[j]]);
    intersect(eligible,finishes[ds[0]]);
    unsigned count=0,first=rows.size();
    for(unsigned k=0;k<eligible.size();++k) {
      count+=std::popcount(eligible[k]);
      if(first==rows.size() && eligible[k])first=64*k+std::countr_zero(eligible[k]);
    }
    require(first<rows.size(),"uncovered decimal permutation");minimum=std::min(minimum,count);
    const Row& r=rows[first];Digits md{}; for(unsigned j=0;j<10;++j)md[j]=r.partner[ds[j]];
    uint64_t n=number(ds),m=number(md),s=n+m;
    require(n>=1000000000ULL && n<10000000000ULL,"bad N length");
    require(m>=1000000000ULL && m<10000000000ULL,"bad M length");
    require(decimalSet(n)==1023 && decimalSet(m)==1023 && decimalSet(s)==1023,"decimal witness failed");
    if(s<10000000000ULL)++ten;else ++eleven;
    used[first]=true;++checked;
  } while(std::next_permutation(ds.begin(),ds.end()));
  require(checked==3265920,"wrong input count");
  std::cout << "{\"templates\":"<<rows.size()<<",\"checked_inputs\":"<<checked
    <<",\"misses\":0,\"direct_decimal_failures\":0,\"minimum_matches\":"<<minimum
    <<",\"ten_digit_sums\":"<<ten<<",\"eleven_digit_sums\":"<<eleven
    <<",\"used_first_witnesses\":"<<std::count(used.begin(),used.end(),true)<<"}\n";
}
