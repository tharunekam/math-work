// Classify each generated labeled lift; record every source, link, resulting
// canonical child and the explicit old-to-canonical vertex permutation.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <set>
#include <string>
#include <vector>
extern "C" int canonical_triples(int,const unsigned char*,unsigned char*,unsigned char*);
static int order_,width_,ntrip_;static std::string outname_;
static std::ofstream witnesses_;static std::set<std::string> children_;
extern "C" void start_maps(int n,const char* child,const char* witness){
 order_=n;outname_=child;ntrip_=n*(n+1)*(n-1)/6;width_=(ntrip_+7)/8;
 witnesses_.open(witness);if(!witnesses_)std::abort();
}
extern "C" void prepare_root(int,const char*,int){std::abort();}
extern "C" int root_representative(unsigned){std::abort();}
extern "C" std::uint64_t expanded(int,const char*,const std::uint16_t*){std::abort();}
extern "C" void check_map(int seed,const char* source,const std::uint16_t* links){
 const int n=order_;int idx=0,old=0;std::array<unsigned char,128> raw{},canon{},permutation{};
 std::string l;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  int bit=(links[i]>>j)&1;l.push_back(bit?'1':'0');
  for(int k=j+1;k<=n;k++,idx++){int value=k==n?bit:source[old++]=='1';if(value)raw[idx>>3]|=1u<<(idx&7);}
 }
 if(idx!=ntrip_||old!=n*(n-1)*(n-2)/6)std::abort();
 if(canonical_triples(n+1,raw.data(),canon.data(),permutation.data()))std::abort();
 std::string key;for(int i=0;i<ntrip_;i++)key.push_back((canon[i>>3]>>(i&7))&1?'1':'0');
 children_.insert(key);witnesses_<<seed<<" "<<l<<" "<<key<<" ";
 for(int i=0;i<=n;i++)witnesses_<<"0123456789abcdef"[permutation[i]];
 witnesses_<<"\n";
}
extern "C" void finish_maps(){
 std::ofstream os(outname_);if(!os)std::abort();
 for(auto &s:children_)os<<s<<"\n";
 witnesses_.close();os.close();if(!os||!witnesses_)std::abort();
 fprintf(stderr,"unique_children=%zu\n",children_.size());
}
