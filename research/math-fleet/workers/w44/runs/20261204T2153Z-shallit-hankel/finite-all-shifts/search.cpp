#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::string;
using F = uint64_t;
constexpr F prime = (F(1) << 61) - 1;
const std::array<Word,4> images = {"12","23","14","32"};

F mul(F a, F b) {
  __uint128_t c = __uint128_t(a)*b;
  F d = (F(c)&prime) + F(c>>61);
  return d >= prime ? d-prime : d;
}
F sub(F a, F b) { return a>=b ? a-b : prime-(b-a); }
F inv(F a) {
  if (!a) throw std::logic_error("zero inverse");
  F v=1,e=prime-2;
  while(e) { if(e&1) v=mul(v,a); a=mul(a,a); e>>=1; }
  return v;
}
Word inflate(const Word& w) {
  Word v; v.reserve(2*w.size());
  for(char c:w) v+=images.at(c-'1');
  return v;
}
std::set<Word> adjacent(const Word& w) {
  std::set<Word> s;
  for(size_t i=0;i+1<w.size();++i) s.insert(w.substr(i,2));
  return s;
}
std::map<Word,size_t> pair_positions() {
  Word p="1";
  for(int depth=0;depth<15;++depth) {
    p=inflate(p);
    auto a=adjacent(p),b=adjacent(inflate(p));
    if(a!=b || std::set<char>(p.begin(),p.end()).size()!=4) continue;
    std::map<Word,size_t> pos;
    for(const auto& pair:a) pos[pair]=p.find(pair);
    return pos;
  }
  throw std::logic_error("pair language did not stabilize");
}
struct Result { uint64_t tested=0; F check=0; int rank=0; size_t k=0; };
Result scan(const Word& w, size_t shift, int max_rank, int tile) {
  const size_t size=w.size();
  std::vector<F> prev2(size+2,1), prev(size),now(size),partial(size+1);
  for(size_t i=0;i<size;++i) prev[i]=F(w[i]-'0');
  Result r; r.tested=tile;
  auto consume=[&](const std::vector<F>& row) {
    if(max_rank>32) return;
    for(int j=0;j<tile;++j) {
      F c=mul(r.check,65537)+row[j];
      r.check=c>=prime?c-prime:c;
    }
  };
  consume(prev);
  for(int n=2;n<=max_rank;++n) {
    const size_t m=size-2*size_t(n)+2;
    partial[0]=1;
    for(size_t j=0;j<m;++j) partial[j+1]=mul(partial[j],prev2[j+2]);
    F running=inv(partial[m]);
    for(size_t j=m;j-- >0;) {
      F inverse=mul(running,partial[j]);
      running=mul(running,prev2[j+2]);
      now[j]=mul(sub(mul(prev[j],prev[j+2]),mul(prev[j+1],prev[j+1])),inverse);
      if(!now[j]) { r.rank=n;r.k=shift+j;return r; }
    }
    r.tested+=tile;
    consume(now);
    prev2.swap(prev);prev.swap(now);
  }
  return r;
}
int main(int argc,char **argv) {
  if(argc!=2) return 2;
  int n=std::stoi(argv[1]);
  if(n<1 || n>65536) return 2;
  auto start=std::chrono::steady_clock::now();
  int depth=0,s=1;while(s<2*n-1){s*=2;++depth;}
  auto positions=pair_positions();
  uint64_t total=0;
  std::cout<<"{\"maximum_order_requested\":"<<n<<",\"modulus\":"<<prime
           <<",\"tile_length\":"<<s<<",\"depth\":"<<depth<<",\"pairs\":[";
  bool comma=false,ok=true;
  for(const auto& [xy,k]:positions) {
    Word w=xy;for(int i=0;i<depth;++i)w=inflate(w);
    Result v=scan(w,k*s,n,s);
    if(comma)std::cout<<",";
    comma=true;
    std::cout<<"{\"pair\":\""<<xy<<"\",\"pair_first_shift\":"<<k
             <<",\"representative_starts\":"<<s<<",\"full_rows_covering_those_starts\":"<<(v.rank?v.rank-1:n);
    if(n<=32) std::cout << R"(,"small_order_fingerprint":)" << v.check;
    total+=v.tested;
    if(v.rank){std::cout<<",\"candidate_order\":"<<v.rank<<",\"candidate_shift\":"<<v.k;ok=false;}
    std::cout<<"}";
    if(!ok)break;
  }
  std::cout<<"],\"all_nonzero_mod_prime\":"<<(ok?"true":"false")
           <<",\"covered_representative_windows_counted_with_multiplicity\":"<<total
           <<",\"seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"}\n";
  return 0;
}
