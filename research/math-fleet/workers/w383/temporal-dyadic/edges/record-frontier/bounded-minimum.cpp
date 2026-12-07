// Compile with c++ -O3 -std=c++17 bounded-minimum.cpp -o bounded-minimum.
// Usage: bounded-minimum logarithm_of_target_order last_free_width
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using Word = std::uint64_t;
using Buckets = std::map<Word,std::vector<Word>>;
constexpr Word tick(Word old) { return old ^ ((old << 1) | (old << 2) | 3); }
Word mask(unsigned width) { return (Word(1) << width) - 1; }
Buckets base(unsigned width, Word minimum) {
  Word size = Word(1) << width, full = size-1, visited = 0;
  std::vector<std::uint8_t> seen(size/8);
  Buckets out;
  for (Word start=0;start<size;start++) {
    if (seen[start/8] & (1 << (start%8))) continue;
    Word word=start,period=0;
    do {
      auto &cell=seen[word/8];
      auto bit=static_cast<std::uint8_t>(1 << (word%8));
      if (cell & bit) throw std::runtime_error("cycle collision");
      cell |= bit;
      word=tick(word)&full;
      period++;
    } while(word!=start);
    visited+=period;
    if (period & (period-1)) throw std::runtime_error("non-dyadic order");
    if (period>=minimum) out[period].push_back(start);
  }
  if (visited!=size) throw std::runtime_error("incomplete base");
  return out;
}
Buckets lift(const Buckets& from,unsigned width,Word minimum) {
  Word top=Word(1) << (width-1), full=mask(width);
  Buckets output;
  for(const auto& bucket:from) {
    Word period=bucket.first;
    if(2*period<minimum) continue;
    const auto& states=bucket.second;
    constexpr unsigned lanes=8;
    for(std::size_t i=0;i<states.size();i+=lanes) {
      std::array<Word,lanes> w{};
      unsigned n=static_cast<unsigned>(std::min<std::size_t>(lanes,states.size()-i));
      for(unsigned j=0;j<n;j++) w[j]=states[i+j];
      for(Word t=0;t<period;t++) for(auto& v:w) v=tick(v);
      for(unsigned j=0;j<n;j++) {
        Word initial=states[i+j],end=w[j]&full;
        if(end==initial+top) output[2*period].push_back(initial);
        else if(end==initial) {
          if(period>=minimum) {
            output[period].push_back(initial);
            output[period].push_back(initial+top);
          }
        } else throw std::runtime_error("failed projection");
      }
    }
  }
  return output;
}
int main(int argc,char** argv) {
  if(argc!=3) return 2;
  const unsigned exponent=static_cast<unsigned>(std::stoul(argv[1]));
  const unsigned last=static_cast<unsigned>(std::stoul(argv[2]));
  constexpr unsigned start=24;
  if(last<start||last>=62||exponent>=62||exponent<last-start) return 2;
  const Word target=Word(1)<<exponent;
  Buckets states=base(start,target>>(last-start));
  for(unsigned j=start+1;j<=last;j++) {
    Word low=target>>(last-j);
    states=lift(states,j,low);
    std::cout<<"width "<<j<<" min "<<low;
    for(const auto& [p,v]:states) std::cout<<" "<<p<<":"<<v.size();
    auto hit=states.lower_bound(target);
    if(hit!=states.end()) {
      Word w=hit->second.front(),p=hit->first,v=w,half=0;
      for(Word t=1;t<=p;t++){v=tick(v);if(t==p/2)half=v;}
      if((v&mask(j))!=w || (half&mask(j))==w ||
         (half&mask(j-1))!=(w&mask(j-1))) throw std::runtime_error("bad witness");
      std::cout<<" witness "<<w<<" exact "<<p<<"\n";
      return 0;
    }
    std::cout<<"\n"<<std::flush;
  }
}
