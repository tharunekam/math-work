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

// Replace a catalogue square's oblong k by a certified dissection of k by k+1.
// Force the greatest label above the target cap first, then enumerate legal
// optional substitutions. The parent is always greater than its constituents.
class Substitutions {
 struct Donor{Mask mask;int add;};
 const std::vector<Mask>& known;
 std::array<std::vector<Donor>,127> donors;
 std::array<int,127> additions;int cap;
 std::vector<std::pair<int,Mask>> trail;
 std::unordered_set<Mask,Hash> expanded,output;
 Mask original;
 static int count(Mask m){return std::popcount(static_cast<uint64_t>(m))+std::popcount(static_cast<uint64_t>(m>>64));}
 void search(Mask m){
   if(!expanded.insert(m).second)return;
   Mask high=m>>cap;
   if(!high && m!=original && !std::binary_search(known.begin(),known.end(),m) && output.insert(m).second){
     std::cout<<hexMask(m)<<" "<<hexMask(original);
     for(auto [k,d]:trail)std::cout<<" "<<k<<" "<<hexMask(d);
     std::cout<<'\n';
   }
   int c=count(m),required=0,top=0;
   forLabels(high,[&](unsigned j){int k=j+cap;required+=additions[k];top=k;});
   if(c+required>cap)return;
   Mask choices=high?(Mask{1}<<(top-1)):m;
   forLabels(choices,[&](unsigned k){
     if(c+additions[k]>cap)return;
     Mask rest=m^(Mask{1}<<(k-1));
     for(const auto& d:donors[k])if(!(rest&d.mask) && c+d.add<=cap){
       trail.emplace_back(k,d.mask);search(rest|d.mask);trail.pop_back();
     }
   });
 }
public:
 Substitutions(const std::vector<Mask>& initial,int cap):known(initial),cap(cap){additions.fill(127);}
 void add(int parent,Mask children){
   if(parent>126 || children>>cap)return;
   if(parent<1 || children>>(parent-1))throw std::runtime_error("nondecreasing substitution");
   int area=0;forLabels(children,[&](unsigned k){area+=k*(k+1);});
   if(area!=parent*(parent+1))throw std::runtime_error("donor area mismatch");
   int n=count(children)-1;
   donors[parent].push_back({children,n});additions[parent]=std::min(additions[parent],n);
 }
 void run(){
   size_t donorsCount=0;for(const auto& r:donors)donorsCount+=r.size();
   for(Mask m:known){original=m;expanded.clear();search(m);}
   std::cerr<<"seeds "<<known.size()<<" donors "<<donorsCount<<" new "<<output.size()<<std::endl;
 }
};
Mask fromHex(const std::string& s){
 Mask x=0;
 for(char c:s){unsigned b=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:16;
   if(b>=16||(x>>124))throw std::runtime_error("invalid donor mask");x=(x<<4)|b;}
 return x;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;int cap=std::stoi(argv[3]);auto bank=readMasks(argv[1]);
 if(cap<1||cap>126)return 2;
 Substitutions s(bank,cap);std::ifstream input(argv[2]);if(!input)return 2;
 std::string mask;int k;while(input>>k>>mask)s.add(k,fromHex(mask));s.run();
}
